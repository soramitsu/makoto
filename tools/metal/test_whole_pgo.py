"""CPU-only checks of whole-word profiling and replay on a scheduled Metal unit."""
from copy import deepcopy
from hashlib import sha256
import json
import unittest

if __package__:
    from . import whole_pgo as pgo, test_carry_pgo as base, test_paired_extract as fixture
else:
    import whole_pgo as pgo
    import test_carry_pgo as base
    import test_paired_extract as fixture


WORDS = 40
TARGET = base.ENTRY, base.GPU, base.WIDTH
LAUNCH = *TARGET, base.GRID
SOURCE = base.SOURCE


def record(name, kind="safe"):
    """Two overlapping high values need different words, even for half-width results."""
    options, unused, assignment, avoid, blocked, conflict = {
        "native": ([], [], {}, {}, [], []),
        "safe": ([[0, 4, 5], [0, 4, 5]], [4], {"0": 0, "2": 4}, {"0": 4, "2": 5}, [], []),
        "zero": ([[0], [0, 4]], [0], {"0": 0, "2": 4}, None, [], []),
        "joint": ([[0], [0]], [0], None, None, [], [0, 2]),
        "blocked": ([[], [4]], [], None, None, [0], []),
    }[kind]
    ranges = [dict(definition=2*i, last_read=8, halves=1, word=WORDS+i, continuous=choices)
              for i, choices in enumerate(options)]
    row = fixture.record(name, peak=74, size=128)
    highest = WORDS-1+len(ranges)
    row["analysis"]["highest_general_register"] = highest
    row["placement"] = dict(main=row["main"], native=deepcopy(row["live"]["native"]),
                            highest=highest, ranges=ranges, unused=unused, assignment=assignment,
                            avoid_mask=avoid, blocked=len(blocked), boundaries=8 if ranges else 0,
                            diagnosis=dict(fits=assignment is not None, blocked=blocked, conflict=conflict))
    return row


def measured():
    plan = dict(extracts=[[16, "split", 2, 1], [8, "low", 2, 0]],
                changes=[[*base.SHORT[0], "early"]], ceiling="max160")
    prepared, count = pgo.extract_mix.lower(SOURCE, plan["extracts"])
    changed = pgo.carry_pgo.carry_placement.lower(prepared, {base.SHORT[0]: "early"})
    unit = pgo.residency.launch.variants(changed, *LAUNCH, fine=True)["max160"]
    row = record("candidate")
    row["source"] = sha256(unit.encode()).hexdigest()
    return plan, row, prepared, count, unit


class WholeProfile(unittest.TestCase):
    def test_real_fit_distinct_from_simultaneous_and_zero_only_assignments(self):
        def score(kind):
            return pgo.priority(record(kind, kind), WORDS)
        self.assertLess(score("native"), score("safe"))
        self.assertLess(score("safe"), score("zero"))
        self.assertLess(score("zero"), score("joint"))
        # Neither individual value is blocked, but both require the same word.
        joint = record("joint", "joint")
        self.assertEqual(joint["placement"]["blocked"], 0)
        self.assertIsNone(joint["placement"]["assignment"])
        self.assertLess(score("zero"), score("blocked"))

    def test_priority_recomputes_the_witness_and_rejects_stale_evidence(self):
        for key, bad in (("highest", 40), ("native", {}), ("main", "0"*64),
                         ("boundaries", 129), ("blocked", 1), ("ranges", []),
                         ("unused", [3]), ("unused", [4, 4]), ("unused", [True]),
                         ("assignment", {"0": 0, "2": 0}), ("assignment", {"0": False, "2": 4}),
                         ("avoid_mask", None), ("avoid_mask", {"0": 4.0, "2": 5}),
                         ("diagnosis", dict(fits=False, blocked=[], conflict=[0, 2]))):
            row = record("changed")
            row["placement"][key] = bad
            with self.subTest(key=key, bad=bad), self.assertRaises(ValueError):
                pgo.priority(row, WORDS)
        for key, value in (("last_read", 128), ("word", 42), ("halves", 0), ("continuous", [40])):
            row = record("range")
            row["placement"]["ranges"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                pgo.priority(row, WORDS)
        joint = record("joint", "joint")
        joint["placement"]["diagnosis"]["conflict"] = []
        with self.assertRaises(ValueError):
            pgo.priority(joint, WORDS)

    def test_shortlist_then_fastest_in_best_measured_class(self):
        rows = {k: record(k) for k in ("default", "slow", "fast", "spill", "unknown")}
        rows["zero"] = record("zero", "zero")
        rows["conflict"] = record("conflict", "joint")
        rows["copy"] = deepcopy(rows["fast"])
        rows["spill"]["pipeline"]["threadgroup_bytes"] = 32
        del rows["unknown"]["live"]
        names, rejected = pgo.shortlist(rows, *TARGET, words=WORDS, limit=3, controls=iter(["spill"]))
        self.assertEqual(names, ["default", "spill", "slow", "fast", "zero"])
        self.assertEqual(rejected, dict(copy="same code as fast", spill="local memory",
                                        unknown="unknown liveness", conflict="timing budget"))
        subset = {name: rows[name] for name in names}
        times = dict(spill=[1]*8, slow=[6]*8, fast=[4]*8, zero=[2]*8)
        sweeps = fixture.native.sweeps(names, times)
        profile = pgo.residency.select(subset, sweeps, *TARGET, controls=["spill"])
        self.assertEqual(profile["winner"], "zero")
        self.assertEqual(pgo.finalist(rows, profile, words=WORDS, controls=iter(["spill"])), "fast")
        self.assertEqual(pgo.finalist(rows, profile, words=WORDS, controls=iter(["fast"])), "slow")
        profile["measured"] = ["default", "spill"]
        self.assertIsNone(pgo.finalist(rows, profile, words=WORDS))
        for bad in (dict(limit=True), dict(limit=0), dict(words=0), dict(words=40.0)):
            with self.assertRaises(ValueError):
                pgo.shortlist(rows, *TARGET, **{"words": WORDS, **bad})

    def test_bind_extracts_then_one_carry_and_replay(self):
        plan, row, prepared, count, unit = measured()
        self.assertEqual(count, 6)
        self.assertIn("max_total_threads_per_threadgroup(160)", unit)
        binding = pgo.bind(SOURCE, *LAUNCH, plan, row, words=WORDS)
        self.assertEqual(binding["input"], sha256(SOURCE.encode()).hexdigest())
        self.assertEqual(binding["carry"]["input_source"], sha256(prepared.encode()).hexdigest())
        self.assertEqual(binding["carry"]["source"], row["source"])
        self.assertEqual(binding["carry"]["changes"], plan["changes"])
        plan["extracts"][0][1] = "other"
        plan["changes"].clear()
        self.assertEqual(pgo.apply(SOURCE, json.loads(json.dumps(binding)), *LAUNCH), unit)

    def test_replay_rejects_changed_source_device_and_stages(self):
        plan, row, _, _, _ = measured()
        binding = pgo.bind(SOURCE, *LAUNCH, plan, row, words=WORDS)
        other = dict(base.GPU, registry_id="different")
        with self.assertRaises(ValueError):
            pgo.apply(SOURCE, binding, base.ENTRY, other, base.WIDTH, base.GRID)
        with self.assertRaises(ValueError):
            pgo.apply(SOURCE+" ", binding, *LAUNCH)
        with self.assertRaises(ValueError):
            pgo.apply(SOURCE, dict(binding, extracts=[]), *LAUNCH)
        with self.assertRaises(ValueError):
            pgo.apply(SOURCE, dict(binding, carry=dict(binding["carry"], changes=[])), *LAUNCH)
        for change in (dict(changes=plan["changes"]*2), dict(extracts=plan["extracts"]*2),
                       dict(ceiling="max128"), dict(changes=[])):
            with self.assertRaises(ValueError):
                pgo.bind(SOURCE, *LAUNCH, {**plan, **change}, row, words=WORDS)
        row["placement"]["assignment"] = None
        with self.assertRaises(ValueError):
            pgo.bind(SOURCE, *LAUNCH, plan, row, words=WORDS)


if __name__ == "__main__":
    unittest.main()
