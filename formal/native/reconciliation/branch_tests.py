"""Portable controls for the projected branch and address semantics."""
from copy import deepcopy
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import branch_helpers as audit, branch_project as project, branch_probe as probe
else:
    import branch_helpers as audit
    import branch_project as project
    import branch_probe as probe

BUNDLE = os.environ.get("MAKOTO_TEST_CORRESPONDENCE")


def table():
    rows = []
    for el in range(4):
        for host in (False, True):
            for reg in (False, True):
                for tbi in (False, True):
                    for bit in (False, True):
                        top = project.Config(el, host, reg, tbi, bit).index()
                        rows.append([top, top+1, (reg or tbi) and bit and (el <= 1 or host)])
    return {k: dict(table=deepcopy(rows), hint=flag, reset=flag)
            for k, flag in zip(audit.MODELS, (False, True, False, True), strict=True)}


class BranchTests(unittest.TestCase):
    def test_address_routes(self):
        m = table()
        self.assertEqual(tuple(audit.verify_models(m)), audit.LOCAL)
        for i in range(64):
            for field in range(3):
                for v in m.values():
                    row = v["table"][i]
                    row[field] = not row[field] if field == 2 else row[field]+1
                with self.assertRaises(ValueError):
                    audit.verify_models(m)
                for v in m.values():
                    row = v["table"][i]
                    row[field] = not row[field] if field == 2 else row[field]-1

    def test_writes(self):
        for field in ("hint", "reset"):
            m = table()
            for v in m.values():
                v[field] = False
            with self.assertRaises(ValueError):
                audit.verify_models(m)

    def test_read_hint(self):
        head = "function Hint_Branch hint = { "
        cfg = project.Config(0, False, False, False, False)
        def run(body):
            proc = project.parse("Hint_Branch", head+body+" }", False)
            code = project.Run(False, {"Hint_Branch": proc}, cfg)
            code.execute("Hint_Branch", [130])
            return code.events
        self.assertEqual(run("return()"), [])
        self.assertEqual(run("Branchtypetaken = hint; return()"), [("hint", 130)])
        with self.assertRaises(ValueError):
            run("Branchtypetaken = missing; return()")

    def test_c_control(self):
        head = project.SIGNATURES["Hint_Branch"][1]+"\n{ "
        with self.assertRaises((ValueError, KeyError)):
            project.parse("Hint_Branch", head+"goto absent; return UNIT; }", True)
        with self.assertRaises(ValueError):
            probe.aligned("unit zcbz314548;")

    def test_cases(self):
        for code in (0,1,2,3,8,9):
            cases = list(probe.scenarios([(128,0,0,0,2,[code,-16])]))
            self.assertEqual(len(cases), 16)
            for row in cases:
                flags = row[2]
                expected = {0: bool(flags & 4), 2: bool(flags & 2), 8: flags & 6 == 2}[code & ~1]
                self.assertEqual(row[-1], expected ^ bool(code & 1))
                self.assertEqual(row[6], 112 if row[-1] else 132)

    @unittest.skipUnless(BUNDLE, "requires the evidence directory")
    def test_archive(self):
        root = Path(BUNDLE)
        base, deps, req = audit.inputs(root)
        audit.bodies.verify(json.loads((root/"all-reports.json").read_bytes()), base)
        arm = root/"arm64"
        memory = arm/"memory"
        ext = audit.memory_calls.extension((memory/"memory-calls.json").read_bytes(), deps)
        report = json.loads((arm/"branches.json").read_bytes())
        self.assertEqual(report["sources"], audit.verify_models(report["models"]))
        self.assertEqual(report["models"], table())
        audit.verify_probe(report["probes"])
        reports = json.loads((memory/"memory-reports.json").read_bytes())
        audit.verify_extension(report["reports"], reports)
        self.assertEqual(len(report["controls"]), 15)
        self.assertEqual(len(ext), 14)
        self.assertEqual(len(list(probe.scenarios(req))), 1308)
        self.assertGreater(len(probe.entry(deps["SailPiece00"], req)), 4096)
        bad = deepcopy(report["probes"])
        bad["snapshot"]["prefix_mask"] = 0
        with self.assertRaises(ValueError):
            audit.verify_probe(bad)
        bad = deepcopy(report["reports"])
        bad["BranchExecution"] = bad["BranchExecution"].replace("combined", "fake")
        with self.assertRaises(ValueError):
            audit.verify_reports(bad)


if __name__ == "__main__":
    unittest.main()
