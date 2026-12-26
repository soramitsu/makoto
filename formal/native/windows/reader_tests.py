"""Check the planner separately from the kernel-checked coverage theorem."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import reader


class ReaderTests(unittest.TestCase):
    def test_local_export_requires_explicit_provenance_mode(self):
        args = ["reader.py", "x86_64", "--inputs", "export", "--makotoc", "makotoc", "--bound", "2"]
        with patch("sys.argv", args), patch("sys.stderr"), self.assertRaises(SystemExit) as error:
            reader.main()
        self.assertEqual(error.exception.code, 2)

    def test_regression_archive_is_regenerated_and_complete(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        check, output = root / "checked", root / "archive"
        check.mkdir()
        image, raw = b"image", b"core"
        origin = {"manifest_sha256": "producer"}
        entry = dict(core=reader.receipt.digest("core", raw),
                     artifact=reader.receipt.digest("artifact", image),
                     toolchain="tool", goals=[["first", "a"], ["second", "b"]], reviewed=False)
        self.enterContext(patch.object(reader, "declarations", return_value="-- reader inputs"))
        self.enterContext(patch.object(reader, "binding", return_value=(image, entry)))
        files = reader.archive("x86_64", image, raw, entry, origin)
        for name, data in files.items():
            (check / name).write_bytes(data)
        reader.export(check, output, files)

        def verify(producer=origin, tool="tool"):
            return reader.check_archive(output, root, "x86_64", producer, tool)

        self.assertEqual(verify()[:2], (raw, entry["goals"]))
        for name in ("Reader.lean", "ReaderInput.lean", "ReaderControls.lean", "ReaderProof.lean",
                     "Batch64.lean", "core.json", "results.json", "lean-toolchain"):
            with self.subTest(name=name):
                (output / name).write_bytes(files[name] + b"!")
                with self.assertRaises(ValueError):
                    verify()
                (output / name).write_bytes(files[name])
        with self.assertRaisesRegex(ValueError, "toolchains"):
            verify(tool="other")
        with self.assertRaisesRegex(ValueError, "results.json"):
            verify(producer={"unsigned": True})
        (check / "ReaderProof.lean").write_bytes(b"-- unchecked")
        with self.assertRaisesRegex(ValueError, "ReaderProof"):
            reader.export(check, root / "bad", files)
        self.assertFalse((root / "bad").exists())
        (output / "Batch0.lean").rename(output / "Extra.lean")
        with self.assertRaisesRegex(ValueError, "inventory"):
            verify()

    def test_exact_producer_inputs(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ("escape.ofuda", "escape.json", "escape.exe", "provenance.json"):
            (root / name).touch()
        with self.assertRaisesRegex(ValueError, "inventory"):
            reader.binding(root, "x86_64")
        (root / "provenance.json").unlink()
        with self.assertRaisesRegex(ValueError, "inventory"):
            reader.binding(root, "x86_64", signed=True)

    def test_plan_requires_byte_paths_and_connected_prefixes(self):
        for line in ('{}', '[false]', '[[], [true]]', '[[], ["0"]]', '[[], [256]]',
                     '[[], [-1]]', '[[], [1], [1, 2]]', '[[], []]', '[[1]]'):
            with self.subTest(line=line), self.assertRaises(ValueError):
                reader.plan(line, 2)
        self.assertEqual(reader.plan('[]', 0), set())
        self.assertEqual(reader.plan('[[], [125]]', 2), {(), (125,)})

    def test_batches_split_at_exact_byte_and_cover_both_ends(self):
        for xs in ((), (1, 2)):
            for markers in ([], [0, 1, 7, 8, 24, 254, 255], [125], range(256)):
                branches = {xs + (i,) for i in markers}
                seen, split = [], []
                for base, count, child in reader.batches(branches, xs):
                    self.assertTrue(0 < count <= reader.refine.BLOCK_SIZE)
                    if child:
                        self.assertEqual((count, child), (1, xs + (base,)))
                        split.append(base)
                    seen.extend(range(base, base + count))
                self.assertEqual(seen, list(range(256)))
                self.assertEqual(split, list(markers))

    def test_no_reads_and_adaptive_cover(self):
        parts, proof = reader.proofs(set())
        self.assertFalse(parts)
        self.assertIn("leaf (by decide +kernel)", proof)
        parts, proof = reader.proofs({(), (125,)})
        self.assertEqual(len(parts), 65)
        self.assertEqual(proof.count("branch (by decide +kernel)"), 2)
        self.assertIn("single (i := 125) node0", proof)


if __name__ == "__main__":
    unittest.main()
