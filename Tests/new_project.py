#!/usr/bin/env python3
"""Write a new project that requires a released version of Triangles, and check what it built.

  new_project.py make RELEASE VERSION FOLDER   RELEASE is a checkout of the tag VERSION
  new_project.py locked RELEASE FOLDER         the project uses exactly that commit
  new_project.py axioms LOG                    only the standard axioms are reported"""
import json, re, subprocess, sys, tomllib
from pathlib import Path

THEOREMS = ("Triangles.six_lower", "Triangles.six_sharp")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def block(readme, version):
    """The lines a reader copies into a lakefile. They must name the version under test."""
    found = [b for b in re.findall(r"^```toml\n(.*?)^```", readme, re.M | re.S) if "[[require]]" in b]
    if len(found) != 1:
        raise SystemExit(f"expected one toml block with a requirement in the README, found {len(found)}")
    needs = tomllib.loads(found[0])["require"]
    if [(r["name"], r["rev"]) for r in needs] != [("triangles", version)]:
        raise SystemExit(f"the README block does not ask for triangles {version}")
    return found[0]


def make(release, version, folder):
    if not re.fullmatch(r"v\d+\.\d+\.\d+", version):
        raise SystemExit("the version must look like v0.1.1")
    lines = block((release / "README.md").read_text(encoding="utf8"), version)
    folder.mkdir()
    (folder / "lean-toolchain").write_text((release / "lean-toolchain").read_text())
    (folder / "lakefile.toml").write_text(
        f'name = "consumer"\ndefaultTargets = ["Consumer"]\n\n{lines}\n[[lean_lib]]\nname = "Consumer"\n', encoding="utf8")
    (folder / "Consumer.lean").write_text((release / "Tests/Smoke.lean").read_text(encoding="utf8"), encoding="utf8")
    (folder / "Axioms.lean").write_text("import Triangles\n\n" + "".join(f"#print axioms {t}\n" for t in THEOREMS))


def locked(manifest, commit):
    found = [p.get("rev") for p in json.loads(manifest)["packages"] if p["name"] == "triangles"]
    if found != [commit]:
        raise SystemExit(f"the project uses {found}, the release is {commit}")


def axioms(log):
    text = " ".join(log.split())
    for name in THEOREMS:
        m = re.search(rf"'{re.escape(name)}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
        if not m:
            raise SystemExit(f"no axiom report for {name}")
        extra = {a.strip() for a in (m[1] or "").split(",") if a.strip()} - STANDARD
        if extra:
            raise SystemExit(f"{name} uses {', '.join(sorted(extra))}")


def main(args):
    if args[:1] == ["make"] and len(args) == 4:
        make(Path(args[1]), args[2], Path(args[3]))
    elif args[:1] == ["locked"] and len(args) == 3:
        head = subprocess.run(["git", "-C", args[1], "rev-parse", "HEAD"], check=True, capture_output=True, text=True)
        locked((Path(args[2]) / "lake-manifest.json").read_text(), head.stdout.strip())
    elif args[:1] == ["axioms"] and len(args) == 2:
        axioms(Path(args[1]).read_text(encoding="utf8"))
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
