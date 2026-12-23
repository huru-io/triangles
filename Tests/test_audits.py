import unittest

from check_audits import check


class AuditTests(unittest.TestCase):
    readme = "`Triangles.one` and `Triangles.two`"
    source = """  let extra := unexpected (← collectAxioms ``Triangles.one)
#print axioms Triangles.one
  let extra := unexpected (← collectAxioms ``Triangles.two)
#print axioms Triangles.two"""
    log = """'Triangles.one' depends on axioms: [propext]
'Triangles.two' does not depend on any axioms"""

    def test_match(self):
        self.assertEqual(check(self.readme, self.source, self.log), 2)

    def test_mutations(self):
        for source, log in [
            (self.source.split("\n", 1)[1], self.log),
            (self.source + "\n#print axioms Triangles.two", self.log),
            (self.source.replace("Triangles.two", "Triangles.other"), self.log),
            (self.source, ""),
            (self.source, self.log + "\n" + self.log),
            (self.source, self.log.replace("Triangles.one", "Triangles.other")),
        ]:
            with self.subTest(source=source, log=log), self.assertRaises(ValueError):
                check(self.readme, source, log)


if __name__ == "__main__":
    unittest.main()
