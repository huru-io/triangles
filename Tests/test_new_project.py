"""Tests for new_project.py. No Lean and no network needed."""
import json, tempfile, tomllib, unittest
from pathlib import Path

from new_project import axioms, block, locked, make

ROOT = Path(__file__).resolve().parents[1]
GOOD = '```toml\n[[require]]\nname = "triangles"\ngit = "https://github.com/huru-io/triangles.git"\nrev = "v1.2.3"\n```\n'
LOG = ("'Triangles.six_lower' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
       "'Triangles.six_sharp' does not depend on any axioms\n")


class Case(unittest.TestCase):
    def test_project(self):
        with tempfile.TemporaryDirectory() as tmp:
            at = Path(tmp)
            (at / "Tests").mkdir()
            for name in ("lean-toolchain", "Tests/Smoke.lean"):
                (at / name).write_text((ROOT / name).read_text())
            (at / "README.md").write_text("text\n" + GOOD)
            make(at, "v1.2.3", at / "new")
            lake = tomllib.loads((at / "new/lakefile.toml").read_text())
            self.assertEqual(lake["require"][0]["rev"], "v1.2.3")
            self.assertEqual(lake["lean_lib"], [{"name": "Consumer"}])
            self.assertIn("import Triangles", (at / "new/Consumer.lean").read_text())
            for version in ("v1.2.4", "main", "v1.2.3; ls", ""):
                with self.subTest(version=version), self.assertRaises(SystemExit):
                    make(at, version, at / "other")

    def test_readme_here_has_one_block(self):
        text = (ROOT / "README.md").read_text(encoding="utf8")
        version = tomllib.loads(text.split("```toml\n")[1].split("```")[0])["require"][0]["rev"]
        block(text, version)

    def test_readme_must_be_clear(self):
        for text in ("", GOOD + GOOD, GOOD.replace("v1.2.3", "main"), GOOD.replace('"triangles"', '"other"')):
            with self.subTest(text=text), self.assertRaises(SystemExit):
                block(text, "v1.2.3")

    def test_locked(self):
        manifest = json.dumps({"packages": [{"name": "triangles", "rev": "a"}, {"name": "mathlib", "rev": "b"}]})
        locked(manifest, "a")
        for text, commit in ((manifest, "b"), ('{"packages": []}', "a")):
            with self.assertRaises(SystemExit):
                locked(text, commit)

    def test_axioms(self):
        axioms(LOG)
        for bad in ("", LOG.replace("propext", "sorryAx"), LOG.replace("six_sharp", "six_blunt")):
            with self.subTest(bad=bad), self.assertRaises(SystemExit):
                axioms(bad)


if __name__ == "__main__":
    unittest.main()
