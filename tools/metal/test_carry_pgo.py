"""CPU-only checks of carry profile generation, launch replay and ranking."""
from copy import deepcopy
from hashlib import sha256
import json
import unittest

if __package__:
    from . import carry_pgo as pgo, test_extract_pgo as base
else:
    import carry_pgo as pgo
    import test_extract_pgo as base


ENTRY, GPU, WIDTH = base.TARGET
GRID = 256
SOURCE = base.fixture.pe.lower(base.SOURCE, carry="left", prologue=False)
SITES = tuple(pgo.carry_placement.cs.enumerate_sites(SOURCE))
SHORT, OTHER = SITES[::2], SITES[1::2]
GOAL = dict(words=40, count=2)


def record(name, *, highest=39, changed=2, conflicts=0, peak=74):
    row = base.fixture.record(name, peak=peak, size=128)
    row["analysis"]["highest_general_register"] = highest
    row["placement"] = dict(main=row["main"], native=deepcopy(row["live"]["native"]),
                            highest=highest, r4_conflicts=conflicts, blocked=1, boundaries=8)
    row["origin"] = dict(changed=changed, located=2)
    return row


def binding(ceiling="max160"):
    # Build the measured unit using the real word rewrite and launch annotation.
    edits = {OTHER[1]: "high", SHORT[0]: "complement"}
    lowered = pgo.carry_placement.lower(SOURCE, edits)
    unit = pgo.residency.launch.variants(lowered, *base.TARGET, GRID, fine=True)[ceiling]
    row = record("measured")
    row["source"] = sha256(unit.encode()).hexdigest()
    return edits, row, unit


class CarryProfile(unittest.TestCase):
    def test_disjoint_site_variants_and_optional_competitor(self):
        rows = list(pgo.variants(SOURCE, iter(SHORT), iter(OTHER)))
        self.assertEqual(rows[0], ("default", {}, SOURCE))
        self.assertEqual(len({text for _, _, text in rows}), 10)
        groups = dict(short=SHORT, competing=OTHER, both=SHORT+OTHER)
        self.assertEqual([name for name, _, _ in rows[1:]],
                         [k+"_"+p for k in groups for p in ("early", "high", "complement")])
        for name, edits, text in rows[1:]:
            group, policy = name.split("_")
            self.assertEqual(edits, dict.fromkeys(groups[group], policy))
            self.assertEqual(text, pgo.carry_placement.lower(SOURCE, edits))
        self.assertEqual(list(pgo.variants(SOURCE, SHORT, [])), rows[:4])
        for short, other in (([], OTHER), (SHORT*2, []), (SHORT, SHORT), (SHORT, OTHER*2),
                             (SHORT, [(5, "mk_value1")])):
            with self.assertRaises(ValueError):
                list(pgo.variants(SOURCE, short, other))

    def test_serialized_profile_recreates_both_ceiling_modes(self):
        for ceiling in ("default", "max160"):
            edits, row, unit = binding(ceiling)
            gpu = dict(GPU)
            profile = pgo.bind(SOURCE, ENTRY, gpu, WIDTH, GRID, edits, row, ceiling=ceiling)
            self.assertEqual(profile["changes"], [[i, n, edits[i, n]] for i, n in sorted(edits)])
            self.assertEqual(profile["library"], row["library"])
            self.assertEqual(profile["native_text"], row["text"])
            self.assertEqual(profile["input_source"], sha256(SOURCE.encode()).hexdigest())
            edits.clear()
            gpu["registry_id"] = "different"
            replay = pgo.apply(SOURCE, json.loads(json.dumps(profile)), *base.TARGET, GRID)
            self.assertEqual(replay, unit)
            self.assertIn("if (i >= 256u)", replay)
            self.assertEqual("max_total_threads_per_threadgroup(160)" in replay, ceiling == "max160")

    def test_reject_changed_launch_source_and_edits(self):
        edits, row, _ = binding()
        profile = pgo.bind(SOURCE, *base.TARGET, GRID, edits, row, ceiling="max160")
        for source, entry, gpu, width, grid in (
                (SOURCE+" ", ENTRY, GPU, WIDTH, GRID), (SOURCE, "other", GPU, WIDTH, GRID),
                (SOURCE, ENTRY, dict(GPU, registry_id="other"), WIDTH, GRID),
                (SOURCE, ENTRY, GPU, 64, GRID), (SOURCE, ENTRY, GPU, WIDTH, GRID-1)):
            with self.assertRaises(ValueError):
                pgo.apply(source, profile, entry, gpu, width, grid)
        changes = profile["changes"]
        for key, bad in (("input_source", "0"*64), ("source", "1"*64), ("ceiling", "max128"),
                         ("ceiling", "fixed"), ("width", float(WIDTH)), ("grid", float(GRID)),
                         ("changes", []), ("changes", changes*2), ("changes", [[5, "mk_value6", "high"]]),
                         ("changes", [[False, *changes[0][1:]], changes[1]]),
                         ("changes", [[*SHORT[0], "unknown"]])):
            with self.subTest(key=key, value=bad), self.assertRaises(ValueError):
                pgo.apply(SOURCE, {**profile, key: bad}, *base.TARGET, GRID)
        for bad in (dict(row, source="0"*64), dict(row, entry="other"),
                    dict(row, pipeline=dict(row["pipeline"], registry_id="other")),
                    dict(row, analysis=dict(row["analysis"], sites=[1]))):
            with self.assertRaises(ValueError):
                pgo.bind(SOURCE, *base.TARGET, GRID, edits, bad, ceiling="max160")

    def test_priority_respects_allocation_and_complete_relocation(self):
        best = record("best")
        self.assertEqual(pgo.priority(best, **GOAL), (False, False, False, 39, 74, 1, 8, 128))
        generic = deepcopy(best)
        generic["placement"]["slot_conflicts"] = generic["placement"].pop("r4_conflicts")
        self.assertEqual(pgo.priority(generic, **GOAL), pgo.priority(best, **GOAL))
        rows = [best, record("conflicts", highest=38, conflicts=2),
                record("partial", highest=38, changed=1), record("wide", highest=40)]
        scores = [pgo.priority(row, **GOAL) for row in rows]
        self.assertEqual(scores, sorted(scores))
        for field, value in (("words", 0), ("words", True), ("count", -1), ("count", 2.0)):
            with self.assertRaises(ValueError):
                pgo.priority(best, **{**GOAL, field: value})

    def test_inconsistent_tracking_and_placement(self):
        for group, key, bad in (("origin", "located", 3), ("origin", "located", 1),
                                ("origin", "changed", -1), ("origin", "changed", True),
                                ("origin", "located", 2.0), ("placement", "highest", 37),
                                ("placement", "main", "a"*64), ("placement", "native", {}),
                                ("placement", "native", dict(peak_halfwords=75, boundaries=128, above_80=0)),
                                ("placement", "blocked", -1), ("placement", "boundaries", -1),
                                ("placement", "r4_conflicts", -1), ("placement", "boundaries", 129)):
            row = record("candidate")
            row[group][key] = bad
            with self.subTest(key=key, bad=bad), self.assertRaises(ValueError):
                pgo.priority(row, **GOAL)

    def test_budget_after_native_screening_and_paired_selection(self):
        rows = {k: record(k) for k in ("default", "spill", "unknown", "tight", "fast", "wide")}
        rows["spill"]["analysis"]["sites"] = [1]
        rows["unknown"].pop("live")
        rows["copy"] = deepcopy(rows["tight"])
        rows["fast"] = record("fast", peak=76)
        rows["wide"] = record("wide", highest=40, peak=70)
        names, excluded = pgo.shortlist(rows, *base.TARGET, **GOAL, limit=2, controls=iter(["spill"]))
        self.assertEqual(names, ["default", "spill", "tight", "fast"])
        self.assertEqual(excluded, dict(spill="local memory", unknown="unknown liveness",
                                        copy="same code as tight", wide="timing budget"))
        measured = {key: rows[key] for key in names}
        sweeps = base.native.sweeps(names, dict(spill=[1]*8, fast=[3]*8, tight=[6]*8))
        profile = pgo.residency.select(measured, sweeps, *base.TARGET, controls=["spill"])
        self.assertEqual(profile["winner"], "fast")
        self.assertEqual(pgo.finalist(rows, profile, **GOAL, controls=["spill"]), "fast")
        for limit in (0, True, 2.5):
            with self.assertRaises(ValueError):
                pgo.shortlist(rows, *base.TARGET, **GOAL, limit=limit)

    def test_finalist_keeps_control_exclusions_and_prioritizes_extent(self):
        rows = {k: record(k) for k in ("default", "fast", "control", "tight", "bad")}
        rows["control"] = record("control", highest=37)
        rows["tight"] = record("tight", highest=38)
        profile = dict(measured=list(rows), excluded={"bad": "unknown"},
                       medians_ns=dict(default=12, fast=2, control=1, tight=8, bad=1))
        self.assertEqual(pgo.finalist(rows, profile, **GOAL, controls=iter(["control"])), "tight")
        profile["measured"] = ["default", "control", "bad"]
        self.assertIsNone(pgo.finalist(rows, profile, **GOAL, controls=["control"]))


if __name__ == "__main__":
    unittest.main()
