"""CPU checks of carry selection from native register lifetimes."""
import unittest

if __package__:
    from . import carry_placement, test_carry_pgo as fixture, whole_schedule as ws
else:
    import carry_placement
    import test_carry_pgo as fixture
    import whole_schedule as ws


def interval(start, end, free=()):
    return dict(definition=start, last_read=end, continuous=list(free),
                word=40+start, halves=2)


A, B, C, D, E = ((0, "mk_value7"), (0, "mk_value8"), (1, "mk_value7"),
                 (1, "mk_value8"), (2, "mk_value7"))


class WholeSchedule(unittest.TestCase):
    def test_half_open_boundaries_and_padding(self):
        sites = {A: (6, 10), B: (9, 11), C: [19, 22], D: (20, 21), E: (21, 22)}
        ranges = [interval(10, 20)]
        self.assertEqual(ws.regions(sites, ranges), (B, C))
        self.assertEqual(ws.regions(sites, ranges, padding=1), (A, B, C, D))
        self.assertEqual(ws.regions(sites, ranges, padding=2), (A, B, C, D, E))

    def test_nested_overlapping_and_disjoint_windows(self):
        ranges = [interval(18, 20), interval(12, 14), interval(10, 16),
                  interval(15, 18), interval(24, 28)]
        sites = {E: (24, 25), D: (20, 24), C: (19, 20), B: (9, 29), A: (2, 10)}
        self.assertEqual(ws.regions(sites, iter(ranges)), (B, C, E))

    def test_blocked_joint_and_all(self):
        # The first value needs one word for its whole lifetime. Neither
        # candidate is continuously available after placing the next two.
        ranges = [interval(0, 4, [0, 1]), interval(1, 2, [0]), interval(2, 3, [1]),
                  interval(5, 8), interval(10, 12, [2])]
        sites = {A: (1, 2), B: (5, 6), C: (10, 11), D: (15, 16)}
        self.assertEqual(ws.regions(sites, ranges), (B,))
        self.assertEqual(ws.regions(sites, ranges, mode="joint"), (A, B))
        self.assertEqual(ws.regions(sites, ranges, mode="all"), (A, B, C))

    def test_shared_last_read_and_duplicate_complements(self):
        sites = {A: (0, 1), B: (1, 2)}
        ranges = [interval(0, 1, [0]), interval(1, 2, [0])]
        self.assertEqual(ws.regions(sites, ranges, words=1, mode="joint"), ())
        # The joint complement already covers every site in the all mode.
        expected = [("joint_0_out_high", {A: "high", B: "high"})]
        self.assertEqual(list(ws.plans(sites, ranges, words=1, forms=("high",))), expected)
        self.assertEqual(list(ws.plans(sites, [], forms=("high",))), expected)
        self.assertEqual(list(ws.plans({}, ranges)), [])

    def test_invalid_intervals_and_policies(self):
        row = interval(1, 2)
        for params in (dict(padding=-1), dict(padding=True), dict(padding=1.5),
                       dict(mode="unknown"), dict(words=0)):
            with self.subTest(params=params), self.assertRaises(ValueError):
                ws.regions({}, [row], **params)
        for ranges in ([row, row], [interval(2, 2)], [interval(1, 2, [40])]):
            with self.subTest(ranges=ranges), self.assertRaises(ValueError):
                list(ws.plans({}, ranges))

    def test_invalid_sites_even_without_pressure(self):
        for key in ((True, "mk_value1"), (-1, "mk_value1"), (0, "tmp"), "mk_value1"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                ws.regions({key: (0, 1)}, [])
        for span in (None, 1, (0,), (0, 1, 2), (1, 1), (2, 1), (-1, 2), (True, 2), (1, 2.0)):
            with self.subTest(span=span), self.assertRaises(ValueError):
                ws.regions({A: span}, [])
        with self.assertRaises(ValueError):
            ws.regions({A: (1, 2), B: (1, 3)}, [])

    def test_distinct_deterministic_rewrites(self):
        a, b, c, d = fixture.SITES[:4]
        sites = {a: (10, 11), b: (15, 16), c: (25, 26), d: (40, 41)}
        ranges = [interval(10, 12), interval(24, 26, [0])]
        groups = [
            ("joint_0_in", [a]), ("joint_0_out", [b, c, d]),
            ("joint_4_in", [a, b]), ("joint_4_out", [c, d]),
            ("all_0_in", [a, c]), ("all_0_out", [b, d]),
            ("all_4_in", [a, b, c]), ("all_4_out", [d]),
        ]
        expected = [(name+"_"+form, dict.fromkeys(keys, form))
                    for name, keys in groups for form in ("high", "early", "complement")]
        rows = list(ws.plans(sites, iter(ranges), paddings=(0, 0, 4)))
        self.assertEqual(rows, expected)
        backwards = dict(reversed(list(sites.items())))
        self.assertEqual(list(ws.plans(backwards, reversed(ranges), paddings=(0, 4))), rows)
        sources = {fixture.SOURCE}
        for _, edits in rows:
            self.assertEqual(list(edits), sorted(edits))
            sources.add(carry_placement.lower(fixture.SOURCE, edits))
        self.assertEqual(len(sources), len(rows)+1)


if __name__ == "__main__":
    unittest.main()
