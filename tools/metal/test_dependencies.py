"""Static dependency fixtures, independent of the Apple toolchain."""

import json
from pathlib import Path
import unittest
from unittest.mock import patch

if __package__:
    from . import dependencies
else:
    import dependencies


def kernel(lines):
    return "define i32 @map(i32 %x, i32 %y) {\n" + "\n".join(lines) + "\n}"


class Dependencies(unittest.TestCase):
    def test_schedule_changes_adjacency_with_identical_depth(self):
        a = "%a = add i32 %x, 1"
        b = "%b = mul i32 %a, 3"
        c = "%c = sub i32 %y, 2"
        d = "%d = mul i32 %c, 5"
        tail = ["%z = add i32 %b, %d", "ret i32 %z"]
        serial = dependencies.analyze(kernel([a, b, c, d] + tail), "map")
        interleaved = dependencies.analyze(kernel([a, c, b, d] + tail), "map")
        self.assertEqual(serial["adjacent"], 3)
        self.assertEqual(interleaved["adjacent"], 1)
        for stats in (serial, interleaved):
            self.assertEqual(stats["depth"], 3)
            self.assertEqual(stats["arithmetic"], 5)
            self.assertEqual(stats["critical_ops"], {"add": 2, "mul": 1})
            self.assertEqual(stats["peak_live"], 2)
            self.assertEqual(stats["ops"], {"mul": 2, "add": 2, "sub": 1})
            self.assertEqual(json.loads(json.dumps(stats)), stats)

    def test_casts_preserve_depth_and_repeated_uses_count_once(self):
        module = kernel([
            '%"with space" = add i32 %x, 1',
            '%a = zext i32 %"with space" to i64',
            "%b = tail call i64 @llvm.fshl.i64(i64 %a, i64 %a, i64 4)",
            "%c = bitcast i64 %b to <2 x i32>",
            "%d = shufflevector <2 x i32> %c, <2 x i32> %c, <2 x i32> <i32 1, i32 0>",
            "%e = extractelement <2 x i32> %d, i32 1",
            "ret i32 %e",
        ])
        stats = dependencies.analyze(module, "map")
        self.assertEqual(stats["ops"], {"add": 1, "llvm.fshl": 1, "shufflevector": 1})
        self.assertEqual(stats["depth"], 3)
        self.assertEqual(stats["adjacent"], 2)
        self.assertEqual(stats["peak_live"], 1)

    def test_phi_backedge_omitted(self):
        module = kernel([
            "entry:",
            "br label %loop",
            "loop:",
            "%i = phi i32 [ 0, %entry ], [ %next, %loop ]",
            "%next = add i32 %i, 1",
            "%test = icmp ult i32 %next, %x",
            "br i1 %test, label %loop, label %end",
            "end:",
            "ret i32 %next",
        ])
        stats = dependencies.analyze(module, "map")
        self.assertEqual(stats["forward_refs"], 1)
        self.assertEqual(stats["depth"], 2)
        self.assertEqual(stats["peak_live"], 2)

    def test_local_depth_and_reachability(self):
        module = """
        define void @entry(ptr %p) {
          %x = load i32, ptr %p
          %a = call i32 @"my helper"(i32 %x)
          %b = call i32 @"my helper"(i32 %a)
          %c = add i32 %x, %b
          store i32 %c, ptr %p
          ret void
        }
        define i32 @"my helper"(i32 %x) {
          %a = mul i32 %x, 3
          %b = sub i32 %a, 1
          ret i32 %b
        }
        define i32 @other() {
          %a = xor i32 1, 3
          ret i32 %a
        }
        """
        stats = dependencies.analyze(module, "entry")
        self.assertEqual(stats["functions"], 2)
        self.assertEqual(stats["depth"], 2)
        self.assertEqual(stats["arithmetic"], 3)
        self.assertEqual(stats["critical_function"], "my helper")
        self.assertEqual(stats["per_function"]["entry"]["depth"], 1)
        self.assertEqual(stats["peak_live"], 2)

    def test_no_local_temporaries_and_missing_entry(self):
        module = kernel(["ret i32 %x"])
        stats = dependencies.analyze(module, "map")
        for key in ("depth", "arithmetic", "adjacent", "peak_live", "forward_refs"):
            self.assertEqual(stats[key], 0)
        self.assertEqual(stats["critical_ops"], {})
        with self.assertRaises(ValueError):
            dependencies.analyze(module, "missing")

    def test_disassemble_without_dispatch(self):
        module = kernel(["%a = add i32 %x, %y", "ret i32 %a"])
        with patch.object(dependencies.subprocess, "check_output", return_value=module) as call:
            stats = dependencies.inspect("sample.air", "map")
            call.assert_called_once_with(
                ["xcrun", "-sdk", "macosx", "metal-opt", "-S", "-o", "-",
                 Path("sample.air").resolve()], text=True)
        self.assertEqual(stats, dependencies.analyze(module, "map"))

    def test_sensitivity_once_per_reachable_body_and_one_disassembly(self):
        module = kernel([
            "%v = insertelement <2 x i32> undef, i32 %x, i32 0",
            "%w = shufflevector <2 x i32> %v, <2 x i32> %v, <2 x i32> <i32 1, i32 0>",
            "%u = extractelement <2 x i32> %w, i32 1",
            "%a = tail call i32 @llvm.fshl.i32(i32 %u, i32 %x, i32 5)",
            "%b = call i32 @helper(i32 %a)",
            "%c = call i32 @helper(i32 %b)",
            "ret i32 %c",
        ]) + """
        define i32 @helper(i32 %x) {
            %a = zext i32 %x to i64
            %b = call i64 @"llvm.fshr.i64"(i64 %a, i64 %a, i64 9)
            %c = trunc i64 %b to i32
            ret i32 %c
        }
        define i32 @unused(i32 %x) {
            %a = call i32 @llvm.fshr.i32(i32 %x, i32 %x, i32 1)
            ret i32 %a
        }
        """
        with patch.object(dependencies.subprocess, "check_output", return_value=module) as call:
            stats = dependencies.inspect_sensitivity("sample.air", "map")
            call.assert_called_once()
        self.assertEqual(stats.pop("sensitivity"), dict(
            with_lanes=4, free_shuffles=1, extracts=1, inserts=1, funnel32=1, funnel64=1))
        self.assertEqual(stats, dependencies.analyze(module, "map"))

    def test_sensitivity_recomputes_longest_path_at_merge(self):
        module = kernel([
            "%a = add i32 %x, 1",
            "%v = insertelement <2 x i32> undef, i32 %y, i32 0",
            "%b = extractelement <2 x i32> %v, i32 0",
            "%c = add i32 %a, %b",
            "ret i32 %c",
        ])
        stats = dependencies.analyze(module, "map", sensitivity=True)
        self.assertEqual(stats["depth"], 2)
        self.assertEqual(stats["sensitivity"], dict(
            with_lanes=3, free_shuffles=2, extracts=1, inserts=1, funnel32=0, funnel64=0))


if __name__ == "__main__":
    unittest.main()
