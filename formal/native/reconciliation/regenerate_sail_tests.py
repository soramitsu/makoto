"""Controls for staging the pinned Arm input without invoking a compiler."""
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

if __package__:
    from . import regenerate_sail as generation
else:
    import regenerate_sail as generation


ARM = os.environ.get("MAKOTO_ARM94")
RELEASE = os.environ.get("MAKOTO_SAIL019")


@unittest.skipUnless(ARM and RELEASE, "set MAKOTO_ARM94 and MAKOTO_SAIL019")
class Inputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        cls.scratch = Path(cls.folder.name)
        cls.args = SimpleNamespace(arm=Path(ARM), release=Path(RELEASE), out=cls.scratch/"build")
        cls.root, cls.arm, cls.release = generation.prepare(cls.args)

    def test_folding_control(self):
        original = self.arm["commands"][1].split()
        changed = generation.recipe(self.arm, no_constant_fold=True)
        self.assertEqual(generation.recipe(self.arm), original)
        self.assertEqual(changed, [x for x in original if x != "-Oconstant_fold"])
        self.assertEqual(len(changed), len(original)-1)
        self.assertIn("-O", changed)

    def test_ambiguous_folding_pass(self):
        for replacement in ("", "-Oconstant_fold -Oconstant_fold"):
            command = self.arm["commands"][1].replace("-Oconstant_fold", replacement)
            with self.assertRaisesRegex(ValueError, "unsupported Arm recipe"):
                generation.recipe({"commands": ["", command]}, no_constant_fold=True)

    def test_source_and_output(self):
        src = self.root/"src"
        self.assertEqual(self.arm["revision"], generation.pin.ARM["new"][0])
        self.assertEqual(len(self.arm["inputs"]), 22)
        self.assertEqual(generation.files(src), {path[4:]: sha for path, sha in self.arm["inputs"]})
        self.assertEqual(generation.files(self.root/"c"), {})
        self.assertFalse((self.root/"z3_problems").exists())
        command = self.arm["commands"][1].split()
        self.assertEqual(command[:8], ["sail", "-dprofile", "-verbose", "1", "-memo_z3",
                                      "-c", "-O", "-Oconstant_fold"])
        self.assertEqual(command[8:-2], list(dict(self.arm["inputs"])))
        self.assertEqual(command[-2:], ["-o", "c/armv9"])

    def test_library(self):
        library = generation.files(self.args.out/"lib")
        self.assertEqual(len(library), 123)
        self.assertEqual(library, self.release["library"])
        self.assertIn(generation.pin.TRANSLATION, library)

    def test_no_output_reuse(self):
        with self.assertRaises(FileExistsError):
            generation.prepare(self.args)

    def test_reject_changed_source(self):
        part = self.root/"src/fetch.sail"
        original = part.read_bytes()
        try:
            part.write_bytes(original+b" ")
            with self.assertRaisesRegex(ValueError, "different ordered new"):
                generation.pin.arm(self.root, "new")
        finally:
            part.write_bytes(original)

    def test_reject_other_revision(self):
        with self.assertRaisesRegex(ValueError, "different bytes for Makefile"):
            generation.pin.arm(self.root, "old")

    def test_no_link_or_changed_archive(self):
        alias = self.scratch/"sail.tbz"
        alias.symlink_to(self.args.release.resolve())
        with self.assertRaises(OSError):
            generation.stage_library(alias, self.scratch/"linked")
        alias.unlink()
        alias.write_bytes(b"not a compiler distribution")
        with self.assertRaisesRegex(ValueError, "different bytes"):
            generation.stage_library(alias, self.scratch/"changed")
        self.assertFalse((self.scratch/"changed").exists())


if __name__ == "__main__":
    unittest.main()
