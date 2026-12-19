"""Synthetic AIR fixtures. No Apple toolkit or GPU required."""

import json
from pathlib import Path
import unittest
from unittest.mock import patch

if __package__:
    from . import air
else:
    import air


MODULE = """
declare float @external(float)
define internal fastcc float @pair.2(float %a) {
entry:
  %scratch = alloca [4 x i64], align 8
  %value = tail call float @external(float %a)
  ret float %value
}

define void @other_kernel(ptr %p) {
  %scratch = alloca [100 x i32], align 4
  store i32 0, ptr %p
  ret void
}

define void @mk_map(ptr %p, i1 %more) #0 {
  br label %loop
loop:                 ; preds = %loop, %0
  %r = load <2 x float>, ptr %p
  %x = extractelement <2 x float> %r, i32 0
  %first = call fastcc float @pair.2(float %x)
  %second = call fastcc float @pair.2(float %first)
  store float %second, ptr %p ; call void @other_kernel(ptr %p)
  br i1 %more, label %loop, label %end, !llvm.loop !12
end:
  ret void
}
!12 = distinct !{!12}
"""


class AIR(unittest.TestCase):
    def test_counts_direct_helpers_once(self):
        stats = air.analyze(MODULE, "mk_map")
        self.assertEqual(stats, dict(instructions=11, loop_edges=1, private_array_bytes=32,
                                     loads=1, stores=1, vector_ops=2, reachable_functions=2,
                                     unknown_array_allocations=0, indirect_calls=0))
        self.assertEqual(json.loads(json.dumps(stats)), stats)
        self.assertEqual(air.analyze(MODULE, "other_kernel")["private_array_bytes"], 400)

    def test_nested_arrays_and_dynamic_allocations(self):
        ir = """
        define void @arrays(i32 %n) {
          %a = alloca [8 x [2 x <2 x half>]], align 16
          %b = alloca [4 x float], i32 3, align 16
          %c = alloca [12 x i8], i32 %n, align 16
          %d = alloca [4 x %struct.Row], align 8
          %e = alloca [8 x i64], align 16, addrspace(3)
          %f = alloca i32, align 4
          ret void
        }
        """
        stats = air.analyze(ir, "arrays")
        self.assertEqual(stats["private_array_bytes"], 64 + 48)
        self.assertEqual(stats["unknown_array_allocations"], 2)

    def test_cycle_and_switch_labels(self):
        ir = """
        define void @start(ptr %fn, i32 %x) {
          switch i32 %x, label %end [
            i32 1, label %case
          ]
        case:
          call void @"with space"()
          call void %fn()
          br label %end
        end:
          ret void
        }
        define void @"with space"() {
          call void @start(ptr null, i32 0)
          ret void
        }
        """
        stats = air.analyze(ir, "start")
        self.assertEqual(stats["instructions"], 7)
        self.assertEqual(stats["reachable_functions"], 2)
        self.assertEqual(stats["indirect_calls"], 1)

    def test_missing_entry_or_malformed_input(self):
        for text, entry in [(MODULE, "external"), (MODULE, "missing"),
                            (MODULE * 2, "mk_map"), ("define void @a() {", "a")]:
            with self.assertRaises(ValueError):
                air.analyze(text, entry)

    def test_uses_metal_opt_without_gpu(self):
        with patch.object(air.subprocess, "check_output", return_value=MODULE) as call:
            data = air.inspect("sample.air", "mk_map")
            call.assert_called_once_with(
                ["xcrun", "-sdk", "macosx", "metal-opt", "-S", "-o", "-",
                 Path("sample.air").resolve()], text=True)
        self.assertEqual(data, air.analyze(MODULE, "mk_map"))


if __name__ == "__main__":
    unittest.main()
