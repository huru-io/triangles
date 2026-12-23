#!/usr/bin/env python3
"""Leak gate: fail if tracked files or reachable history mention private names.

Patterns (Python regex, one per line, '#' comments) come from .leak-denylist
(public, generic) and the LEAK_DENYLIST_PRIVATE Actions secret (private repo
names, internal hosts). Private matches are reported by location only so the
log never repeats the sensitive value. Secrets are gitleaks' job.
"""
import os
import re
import subprocess
import sys

SELF = {".leak-denylist", ".github/leak_gate.py", ".github/workflows/leak-gate.yml"}


def patterns(text, kind):
    out = []
    for n, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if line and not line.startswith("#"):
            out.append((kind, n, line if kind == "public" else "", re.compile(line)))
    return out


def git(*args):
    return subprocess.run(["git", *args], check=True, capture_output=True).stdout


def readable(data):
    """Keep text intact and scan printable runs anywhere, including image metadata."""
    if b"\0" in data:
        data = b"\n".join(re.findall(rb"[\x20-\x7e]{6,}", data))
    return data.decode("utf8", "replace")


def main():
    pats = patterns(open(".leak-denylist", encoding="utf8").read(), "public")
    private = os.environ.get("PRIVATE_DENYLIST", "")
    public_only = (os.environ.get("GITHUB_EVENT_NAME") == "pull_request"
                   or os.environ.get("GITHUB_REF", "refs/heads/main") != "refs/heads/main")
    if private.strip():
        pats += patterns(private, "private")
    elif public_only:
        print("Checking public deny list without repository secrets")
    else:
        print("::error::LEAK_DENYLIST_PRIVATE secret missing; failing closed")
        return 1
    hits = 0

    def scan(where, text):
        nonlocal hits
        for i, line in enumerate(text.splitlines(), 1):
            for kind, n, shown, rx in pats:
                if rx.search(line):
                    hits += 1
                    what = f"public pattern {shown!r}" if shown else f"private pattern #{n}"
                    print(f"::error::{where}:{i}: {what}")

    for number, path in enumerate(git("ls-files", "-z").decode().split("\0"), 1):
        if not path or path in SELF or not os.path.isfile(path):
            continue
        # A path that matches a private pattern is never printed. The number is
        # the file's position in `git ls-files`.
        hidden = any(kind == "private" and rx.search(line)
                     for line in path.splitlines() for kind, _, _, rx in pats)
        where = f"file {number}" if hidden else path
        scan(f"path of {where}", path)
        scan(where, readable(open(path, "rb").read()))
    scan("history(messages)", git("log", "HEAD", "--format=%an <%ae>%n%cn <%ce>%n%B").decode("utf8", "replace"))
    # Inspect each historical path and each distinct blob, including deleted
    # files and merge resolutions. Git patches mix text with compressed data.
    seen_paths, seen_blobs = set(), set()
    for commit in git("rev-list", "HEAD").splitlines():
        for entry in git("ls-tree", "-rz", commit).split(b"\0"):
            if not entry:
                continue
            info, raw_path = entry.split(b"\t", 1)
            _, kind, oid = info.split()
            path = raw_path.decode("utf8", "replace")
            if path in SELF:
                continue
            if path not in seen_paths:
                scan("history(paths)", path)
                seen_paths.add(path)
            if kind == b"blob" and oid not in seen_blobs:
                scan("history(blob " + oid.decode() + ")", readable(git("cat-file", "blob", oid)))
                seen_blobs.add(oid)
    if hits:
        print(f"Leak gate: {hits} finding(s). Internal notes belong in private repos.")
        return 1
    print("Leak gate: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
