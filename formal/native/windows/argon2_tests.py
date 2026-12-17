"""Exercise Argon2 source controls and replay the general equations in Lean."""

from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import argon2
import refine


def matrix(words):
    rows = [", ".join(map(str, words[i:i + 4])) for i in range(0, 16, 4)]
    return "⟨" + ", ".join(f"⟨{row}⟩" for row in rows) + "⟩"


class Argon2Tests(unittest.TestCase):
    def test_pinned_function_and_changed_cost_guard(self):
        self.assertIn("memory < 8 * lanes", argon2.guard())
        edited = argon2.HOST.read_text(encoding="utf-8").replace("memory < 8 * lanes", "memory < 4 * lanes")
        with patch.object(Path, "read_text", return_value=edited), self.assertRaisesRegex(ValueError, "host_crypto"):
            argon2.guard()

    def test_changed_permutation_schedule(self):
        c = "G(v0, v4, v8, v12);\n" * 8
        lean = "let ⟨v0,v4,v8,v12⟩ := f ⟨v0,v4,v8,v12⟩\n" * 8
        argon2.check_schedule(c, lean)
        for wrong in (c.replace("v12", "v13", 1), c + c, ""):
            with self.assertRaisesRegex(ValueError, "permutations differ"):
                argon2.check_schedule(wrong, lean)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires the pinned Lean tools")
    def test_permutation_and_cost(self):
        names = ("admitted", "layout_correct", "mask", "add_correct", "g_correct", "permutation_correct")
        source = refine.module_path("Argon2").read_text(encoding="utf-8")
        source += "\nopen Windows.Argon2\n"
        source += "local instance (m t p : Nat) : Decidable (accepted m t p) := by unfold accepted; infer_instance\n"
        for words in argon2.vectors():
            source += f"#guard Spec.permutation {matrix(words)} == {matrix(argon2.permutation(words))}\n"
        for m, t, p, seg, lane, blocks in argon2.sizes():
            source += f"#guard decide (accepted {m} {t} {p}) == {str(bool(seg)).lower()}\n"
            if seg:
                source += (f"#guard (let s := layout {m} {p}; "
                           f"s.segment == {seg} && s.lane == {lane} && s.blocks == {blocks})\n")
        source += "".join(f"#print axioms Windows.Argon2.{name}\n" for name in names)
        with tempfile.TemporaryDirectory() as tmp:
            refine.prepare_toolchain(Path(tmp))
            self.assertEqual(refine.compile_module(Path(tmp), "Argon2", source),
                             [refine.axioms(f"Windows.Argon2.{name}") for name in names])
