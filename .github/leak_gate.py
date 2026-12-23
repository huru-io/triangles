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

    for path in git("ls-files", "-z").decode().split("\0"):
        if not path or path in SELF or not os.path.isfile(path):
            continue
        data = open(path, "rb").read()
        if b"\0" in data:
            data = b"\n".join(re.findall(rb"[\x20-\x7e]{6,}", data))
        scan(path, path + "\n" + data.decode("utf8", "replace"))
    excl = [f":(exclude){p}" for p in SELF]
    scan("history(messages)", git("log", "HEAD", "--format=%an <%ae>%n%cn <%ce>%n%B").decode("utf8", "replace"))
    scan("history(diffs)", git("log", "HEAD", "-p", "--no-ext-diff", "--text", "--format=", "--", ".", *excl).decode("utf8", "replace"))
    if hits:
        print(f"Leak gate: {hits} finding(s). Internal notes belong in private repos.")
        return 1
    print("Leak gate: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
