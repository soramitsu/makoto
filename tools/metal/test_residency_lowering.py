"""Contracts for opt-in batch scheduling and exact grid specialization."""
import unittest

if __package__:
    from . import exact_grid, residency, stagger
else:
    import exact_grid
    import residency
    import stagger

GPU = dict(registry_id="1", max_threads=1024, simd_width=32)
KERNEL = """kernel void emit(uint index [[thread_position_in_grid]]) {
    // Do not change the later guard.
    constexpr uint n = COUNT;
    if (index >= 128u) return;
    if (index >= 64u) return;
}
"""
BODY = """    ulong v2;
    ulong v3;
    ulong v4;
    ulong l1_v2;
    ulong l1_v3;
    ulong l1_v4;
    v2 = v0[v1];
    l1_v2 = l1_v0[l1_v1];
    v3 = ulong(1ul);
    l1_v3 = ulong(1ul);
    v4 = v2 + v3;
    l1_v4 = l1_v2 + l1_v3;
    v0[v1] = v4;
    l1_v0[l1_v1] = l1_v4;
"""
SOURCE = """static inline __attribute__((always_inline)) void mk_batch2_3(thread ulong *v0, uint v1, thread ulong *l1_v0, uint l1_v1) {
""" + BODY + """    return;
}
""" + KERNEL


class Lowering(unittest.TestCase):
    def test_exact_guard_only(self):
        other = KERNEL.replace("void emit", "void other")
        self.assertEqual(exact_grid.specialize(other+KERNEL,"emit",128),
                         other+KERNEL.replace("    if (index >= 128u) return;\n",""))

    def test_wrong_size_index_or_control_flow(self):
        for grid in (0, True, 1.0, 129, 1<<32):
            with self.assertRaises(ValueError):
                exact_grid.specialize(KERNEL,"emit",grid)
        for source in (KERNEL*2, KERNEL.replace("uint index","uint3 index"),
                       KERNEL.replace("    //","    index++; //"), KERNEL.replace("index >=", "n >=")):
            with self.assertRaises(ValueError):
                exact_grid.specialize(source,"emit",128)

    def test_lane_order_preserved(self):
        changed = stagger.lower(SOURCE,3)
        self.assertNotEqual(changed,SOURCE)
        self.assertIn("    v4 = v2 + v3;\n    l1_v2 =",changed)
        self.assertCountEqual(changed.splitlines(),SOURCE.splitlines())
        for prefix in ("v","l1_v"):
            def lane(text):
                return [row for row in text.splitlines() if row.startswith("    "+prefix)]
            self.assertEqual(lane(changed),lane(SOURCE))

    def test_malformed_or_opaque_keeps_source(self):
        for bad in (SOURCE.replace("l1_v4 = l1_v2","l1_v4 = v2"),
                    SOURCE.replace("ulong(1ul)","unknown(1ul)"),SOURCE.replace("batch2","device")):
            self.assertEqual(stagger.lower(bad,4),bad)
        for n in (True, 0, -1, 65, 1.5):
            with self.assertRaises(ValueError):
                stagger.lower(SOURCE,n)

    def test_composition(self):
        out = residency.variants(SOURCE,"emit",GPU,128,128,
                                 chunks=(2,),carries=iter(["right"]),exact=True)
        self.assertEqual(list(out),["plain","chunk2","plain_right","chunk2_right"])
        for k,text in out.items():
            self.assertNotIn("index >= 128u",text)
            self.assertEqual(text.count("[[max_total_threads_per_threadgroup(128)]]"),1)
            self.assertEqual(text.count("mk_pair_add_right("),3 if k.endswith("right") else 0)
        ordinary = residency.variants(KERNEL,"emit",GPU,128,128)["plain"]
        self.assertIn("index >= 128u",ordinary)


if __name__ == "__main__":
    unittest.main()
