"""Match documented theorems to Lean checks and their emitted reports."""
from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
NAME = r"Triangles\.[A-Za-z_][A-Za-z0-9_']*"


def check(readme, source, log=None):
    expected = set(re.findall(r"`(" + NAME + r")`", readme))
    if not expected:
        raise ValueError("No documented theorems")
    records = {
        "audit": re.findall(r"^  let extra := unexpected \(← collectAxioms ``(" +
                            NAME + r")\)$", source, re.M),
        "print": re.findall(r"^#print axioms (" + NAME + r")$", source, re.M),
    }
    if log is not None:
        records["output"] = re.findall(
            r"'(" + NAME + r")' (?:depends on axioms|does not depend on any axioms)", log)
    for kind, names in records.items():
        seen = Counter(names)
        if seen != Counter(expected):
            raise ValueError((kind, sorted(expected - seen.keys()),
                              sorted(seen.keys() - expected),
                              sorted(k for k, v in seen.items() if v > 1)))
    return len(expected)


if __name__ == "__main__":
    readme = (ROOT / "README.md").read_text()
    source = (ROOT / "Tests/Axioms.lean").read_text()
    log = Path(sys.argv[1]).read_text() if len(sys.argv) == 2 else None
    print(f"Matched {check(readme, source, log)} documented theorems")
