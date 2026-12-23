"""Regression checks for the measurement protocol and archived runs."""

import csv
import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

import numpy as np

import bend8
import continuation
import crossing
import fourlate
import horizon5
import ninth
import paired
import plateau
import rebound
import recall
import reconsider
import range14
import rescue
import ridge6
import stalls
import sweep
import trough7
import turns
import twins
import wide
from benchmark import BudgetReached, MAX, SCALE, Trial
from compare import (FOCUS, hits, holdout_runs, overhead, paired_times, replay_times,
                     serial_weierstrass_times, short_runs, validation_runs, versions,
                     weierstrass_runs)
from summarize import ARCHIVE, CHECKPOINTS, TARGETS, check_trial, read_trials, summarize


class RecorderTests(unittest.TestCase):
    def assert_preserved(self, previous, current):
        self.assertEqual(previous.keys(), current.keys())
        losses = set()
        for k, before in previous.items():
            after = current[k]
            self.assertLessEqual(float(after["best"]), float(before["best"]), k)
            for n in CHECKPOINTS:
                if n <= int(before["budget"]) and float(after[f"gap{n}"]) > float(before[f"gap{n}"]):
                    losses.add((k, n))
            for t in TARGETS:
                if before[f"n{t}"]:
                    self.assertTrue(after[f"n{t}"], (k, t))
                    self.assertLessEqual(int(after[f"n{t}"]), int(before[f"n{t}"]), (k, t))
            # Only high-dimensional Weierstrass changed in the archived suites.
            if k[0] < 320 or k[1] != 16:
                for field, value in before.items():
                    if field != "duration_us" and not field.startswith("us"):
                        self.assertEqual(value, after[field], (k, field))
        self.assertFalse(losses, losses)

    def test_large_instance_selection_preserves_each_identifier(self):
        options = "dimensions: 320,640 function_indices: 16"
        selections = []

        class Suite:
            def __init__(self, name, selected, options):
                selections.append((name, selected, options))
                self.selection = selected

            def get_problem_by_function_dimension_instance(self, f, d, instance):
                return self.selection, f, d, instance

        with patch.object(paired.benchmark.cocoex, "Suite", Suite):
            suites = paired.InstanceSuites([*range(1100, 0, -1), 500], options)
            sparse = paired.InstanceSuites([2300, 70, 70], options)
        self.assertEqual(selections, [("bbob-largescale", "instances:" + group, options)
                                      for group in ("1-500", "501-1000", "1001-1100", "70,2300")])
        for i, group in [(1, "1-500"), (500, "1-500"), (501, "501-1000"),
                         (1000, "501-1000"), (1001, "1001-1100"), (1100, "1001-1100")]:
            self.assertEqual(suites.get_problem_by_function_dimension_instance(16, 640, i),
                             ("instances:" + group, 16, 640, i))
        self.assertEqual(sparse.get_problem_by_function_dimension_instance(16, 320, 70),
                         ("instances:70,2300", 16, 320, 70))

    def test_long_scattered_instance_lists_are_split_before_calling_coco(self):
        ids = ridge6.studies()["extension640"][2]
        self.assertGreater(len(",".join(map(str, ids))), 200)
        with patch.object(paired.benchmark.cocoex, "Suite", side_effect=lambda _, group, opts: group):
            selections = paired.InstanceSuites(ids, "function_indices: 16").by_instance
        self.assertEqual(set(selections), set(ids))
        for i, group in selections.items():
            values = group.removeprefix("instances:")
            self.assertLessEqual(len(values), 160)
            self.assertIn(str(i), values.split(","))

    def test_shared_grid_and_exact_thresholds(self):
        class Objective:
            _best_value = -100.

            def __init__(self):
                self.points = []

            def __call__(self, point):
                self.points.append(point.copy())
                return [0., -50., -50., -90., -99.][len(self.points) - 1]

        problem = Objective()
        trial = Trial(problem, 5)
        with self.assertRaises(ValueError):
            trial(np.array([-5.]))
        trial(np.zeros(1))
        trial(np.array([-5.]))
        trial.grid(np.array([0], dtype=np.uint64))
        trial(np.array([5.]))
        trial.grid(np.array([MAX], dtype=np.uint64))
        with self.assertRaises(BudgetReached):
            trial(np.zeros(1))
        self.assertEqual(len(problem.points), 5)
        self.assertEqual(problem.points[0][0], (SCALE // 2) * (10. / MAX) - 5.)
        self.assertEqual([x[0] for x in problem.points[1:]], [-5., -5., 5., 5.])
        row = trial.summary(trial.elapsed[-1])
        self.assertEqual([row[f"n{p}"] for p in TARGETS], [2, 4, 5])

    def test_q48_rounding_across_binary64_boundary(self):
        # Include halfway cases and both sides of the rounding shortcut.
        inputs = [0., 0.5 / SCALE, 1.5 / SCALE, np.nextafter(16., 0.), 16.,
                  np.nextafter(16., 17.), 1024., 2.**100]
        values = inputs + [-v for v in inputs]
        stream = iter(values)
        trial = Trial(lambda _: next(stream), len(values))
        for expected in values:
            self.assertEqual(trial(np.zeros(1)), round(float(expected) * SCALE) / SCALE)

    def test_misses_stay_in_denominator(self):
        rows = read_trials(ARCHIVE, full=True)
        selection = {k: v for k, v in rows.items() if k[0] == 640 and k[3] == "diag-CMA"}
        record = next(summarize(selection, range(1, 25)))
        self.assertEqual((record["cases"], record["hits"]), (120, 49))
        self.assertEqual((record["half_calls"], record["half_ms"]), ("", ""))
        with self.assertRaises(ValueError):
            check_trial(dict(next(iter(selection.values())), n50="1", us50="1"))

    def test_matched_problems_and_learn_prefixes(self):
        fixed = read_trials(ARCHIVE, full=True)
        scaled = read_trials(ARCHIVE.with_name("scaled.csv.gz"), full=True, scaled=True)
        self.assertEqual(fixed.keys(), scaled.keys())
        for key, a in fixed.items():
            b = scaled[key]
            for field in ("seed", "f0", "fopt"):
                self.assertEqual(a[field], b[field], key)
            if key[3] != "Makoto":
                continue
            cap = min(int(a["budget"]), int(b["budget"]))
            for n in CHECKPOINTS:
                if n <= cap:
                    self.assertEqual(a[f"gap{n}"], b[f"gap{n}"], key)
            for p in TARGETS:
                early = [min(int(r[f"n{p}"] or cap + 1), cap + 1) for r in (a, b)]
                self.assertEqual(*early, msg=key)

    def test_reference_solvers_reproduce_original_measurements(self):
        for name in ("trials.csv.gz", "scaled.csv.gz", "serial.csv.gz"):
            scaled, full = name == "scaled.csv.gz", name != "serial.csv.gz"
            original = ARCHIVE.parent / "retraced" / name
            before = read_trials(original, full=full, scaled=scaled)
            after = read_trials(ARCHIVE.with_name(name), full=full, scaled=scaled)
            self.assertEqual(before.keys(), after.keys())
            if not full:
                self.assertEqual(len(after), 144 * 6)
                self.assertEqual({k[2] for k in after}, {10})
                self.assert_preserved(before, after)
            for key, row in after.items():
                for field, value in row.items():
                    if field.startswith("us") or field == "duration_us":
                        continue
                    if key[3] != "Makoto" or field in ("f0", "fopt", "seed", "budget"):
                        self.assertEqual(value, before[key][field], (key, field))

    def test_previous_losses_and_paired_replays(self):
        fixed = versions(False)
        scaled = versions(True)
        losses = []
        for runs, prior_losses, recovered, gains, high, expected in [
            (fixed, 5, 5, 0, 82, (10, 10, 8)), (scaled, 3, 0, 0, 88, (10, 10, 9))
        ]:
            original, blocks, adaptive, walsh, ray, projected, recovery, blended, previous, current = runs
            lost = hits(original) - hits(blocks)
            losses.append(lost)
            self.assertEqual(len(lost), 18)
            self.assertEqual(len(lost & hits(current)), 18 if runs is fixed else 10)
            previous_losses = hits(adaptive) - hits(walsh)
            self.assertEqual(len(previous_losses), prior_losses)
            self.assertEqual(len(previous_losses & hits(current)), recovered)
            self.assertEqual(len(hits(projected) - hits(ray)), 8 if runs is fixed else 9)
            self.assertEqual(len(hits(previous) - hits(projected)), int(runs is fixed))
            self.assertEqual(len(hits(current) - hits(previous)), gains)
            self.assert_preserved(projected, recovery)
            self.assert_preserved(recovery, blended)
            self.assert_preserved(blended, previous)
            self.assert_preserved(previous, current)
            self.assertEqual(current[320, 16, 11]["n50"], "436")
            self.assertEqual(current[640, 16, 11]["n50"], "732")
            large = {k for k in current if k[0] >= 320 and k[1] >= 15}
            self.assertEqual(len(large), 100)
            self.assertEqual(len(hits(current) & large), high)
            for f, count in zip(FOCUS, expected):
                keys = {k for k in large if k[1] == f}
                self.assertFalse(hits(walsh) & keys)
                self.assertEqual(len(hits(current) & keys), count)
        self.assertEqual(len(losses[0] & losses[1]), 7)
        times = paired_times(ARCHIVE.with_name("paired.csv.gz"), *fixed[-2:], repeats=6)
        counts = {(field, group): n for field, group, n, *_ in times}
        self.assertEqual(counts["stop50", "all"], 720)
        self.assertEqual(counts["us50", "all"], 670)
        self.assertEqual(counts["us50", "f15-24"], 257)
        self.assertEqual(counts["stop50", "multi320+"], 100)
        self.assertEqual(counts["us50", "multi320+"], 82)
        self.assertEqual(counts["stop50", "focus320+"], 30)
        times = serial_weierstrass_times(ARCHIVE.with_name("weierstrass-serial.csv.gz"),
                                         *fixed[-2:])
        counts = {(field, group): n for field, group, n, *_ in times}
        self.assertEqual(counts["stop50", "all"], 10)
        self.assertEqual(counts["us50", "multi640"], 5)

    def test_weierstrass_keeps_productive_sweeps(self):
        path = ARCHIVE.with_name("weierstrass.csv.gz")
        previous, current = weierstrass_runs(path)
        self.assertEqual((len(hits(previous)), len(hits(current))), (130, 130))
        self.assertEqual(current[320, 16, 24]["n50"], "295")
        self.assert_preserved(previous, current)
        times = paired_times(path, previous, current)
        counts = {(field, group): n for field, group, n, *_ in times}
        self.assertEqual(counts["stop50", "all"], 130)

    def test_three_family_regressions(self):
        path = ARCHIVE.with_name("validation.csv.gz")
        previous, current = validation_runs(path)
        self.assertEqual((len(hits(previous)), len(hits(current))), (117, 117))
        self.assertEqual(sum(int(current[k]["n50"]) <= 1024 for k in hits(current)), 110)
        self.assert_preserved(previous, current)
        times = paired_times(path, previous, current)
        counts = {(field, group): n for field, group, n, *_ in times}
        self.assertEqual(counts["stop50", "focus320+"], 120)

    def assert_prefixes(self, short, long):
        for a, b in zip(short, long):
            self.assertEqual(a.keys(), b.keys())
            for k, row in a.items():
                cap = int(row["budget"])
                for field in ("seed", "f0", "fopt", *(f"gap{n}" for n in CHECKPOINTS if n <= cap)):
                    self.assertEqual(row[field], b[k][field], (k, field))
                for t in TARGETS:
                    hit = b[k][f"n{t}"]
                    self.assertEqual(row[f"n{t}"], hit if hit and int(hit) <= cap else "", (k, t))

    def check_repeats(self, path, runs, repeats):
        times = paired_times(path, *runs, repeats=repeats)
        counts = {(field, group): n for field, group, n, *_ in times}
        self.assertEqual(counts["stop50", "all"], len(runs[0]))

    def test_weierstrass_recovery(self):
        path = ARCHIVE.with_name("holdout.csv.gz")
        runs = holdout_runs(path)
        self.assert_preserved(*runs)
        self.check_repeats(path, runs, 2)
        for d, i, n in [(320, 89, 613), (320, 132, 647), (640, 105, 868), (640, 127, 817)]:
            self.assertEqual(runs[1][d, 16, i]["n50"], str(n))

    def test_previous_search_reproduces_archived_problems(self):
        old = ARCHIVE.parent / "retraced"
        first = dict(weierstrass_runs(old / "weierstrass.csv.gz")[1])
        first.update(validation_runs(old / "validation.csv.gz")[1])
        first.update(holdout_runs(old / "holdout.csv.gz")[1])
        first.update(validation_runs(old / "audit.csv.gz", functions=(16,),
                                     instances=range(136, 386))[1])
        first.update(validation_runs(old / "fresh.csv.gz", functions=(16,),
                                     instances=range(386, 436))[1])
        replay = dict(weierstrass_runs(ARCHIVE.with_name("weierstrass.csv.gz"))[0])
        replay.update(validation_runs(ARCHIVE.with_name("validation.csv.gz"))[0])
        replay.update(holdout_runs(ARCHIVE.with_name("holdout.csv.gz"))[0])
        replay.update(validation_runs(ARCHIVE.with_name("audit.csv.gz"), functions=(16,),
                                      instances=range(136, 486))[0])
        replay = {k: row for k, row in replay.items() if k[2] <= 435}
        self.assertEqual(first.keys(), replay.keys())
        self.assertEqual(len(replay), 950)
        for k, before in first.items():
            for field, value in before.items():
                if field not in ("duration_us", "better_prefixes", "worse_prefixes") and not field.startswith("us"):
                    self.assertEqual(value, replay[k][field], (k, field))

    def test_two_fixed_misses_and_repeats(self):
        path = ARCHIVE.with_name("audit.csv.gz")
        runs = validation_runs(path, functions=(16,), instances=range(136, 486))
        self.check_repeats(path, runs, 2)
        self.assert_preserved(*runs)
        fixed_hits = [{k for k in hits(run) if int(run[k]["n50"]) <= 1024} for run in runs]
        self.assertEqual(fixed_hits[1] - fixed_hits[0], {(640, 16, 400), (640, 16, 416)})
        self.assertEqual(set(runs[1]) - fixed_hits[1], {(640, 16, i) for i in (440, 446, 468, 472, 476)})
        self.assertEqual(set(runs[1]) - hits(runs[1]), {(640, 16, 476)})
        replay = ARCHIVE.with_name("replay-times.csv.gz")
        self.assertEqual(len(list(replay_times(replay))), 2)
        fixed = validation_runs(replay, dimensions=(640,), functions=(16,),
                                instances=(400, 416), scaled=False)
        self.assert_prefixes(fixed, [{k: r[k] for k in fixed[0]} for r in runs])
        changes = {k: r["better_prefixes"] for k, r in runs[1].items() if int(r["better_prefixes"])}
        self.assertEqual(changes, {(640, 16, 400): "1777", (640, 16, 416): "1771"})
        self.assertEqual(runs[0][640, 16, 400]["n50"], "1067")
        self.assertEqual(runs[0][640, 16, 416]["n50"], "1033")
        for i, n in [(230, 1013), (302, 1016), (385, 911), (388, 744), (400, 795), (416, 829)]:
            self.assertEqual(runs[1][640, 16, i]["n50"], str(n))

    def test_independent_short_fixed_and_scaled_runs(self):
        fixed = ARCHIVE.with_name("fresh-fixed.csv.gz")
        scaled = ARCHIVE.with_name("fresh.csv.gz")
        main = holdout_runs(fixed, scaled=False, fresh=True)
        long = holdout_runs(scaled, fresh=True)
        self.assert_prefixes(main, long)
        self.assertEqual(hits(main[0]), hits(main[1]))
        self.assertEqual(set(main[1]) - hits(main[1]), {(640, 16, 1038), (640, 16, 1040)})
        self.assertEqual([len(hits(r)) for r in long], [100, 100])
        for path, runs, repeats in [(fixed, main, 4), (scaled, long, 2)]:
            self.check_repeats(path, runs, repeats)
            self.assert_preserved(*runs)
        for name in ("short.csv.gz", "short-repeat.csv.gz",
                     "runtime-short.csv.gz", "runtime-short-repeat.csv.gz"):
            path = ARCHIVE.with_name(name)
            early = short_runs(path)
            self.assert_prefixes(early, main)
            self.check_repeats(path, early, 24)
            self.assert_preserved(*early)

    def test_short_sphere_control(self):
        first = short_runs(ARCHIVE.with_name("sphere.csv.gz"), 1)
        for name in ("sphere.csv.gz", "sphere-repeat.csv.gz",
                     "runtime-sphere.csv.gz", "runtime-sphere-repeat.csv.gz"):
            path = ARCHIVE.with_name(name)
            runs = short_runs(path, 1)
            self.assert_prefixes(first, runs)
            self.check_repeats(path, runs, 24)
            self.assert_preserved(*runs)

    def test_early_proposal_screen(self):
        def load(name):
            with ARCHIVE.with_name(name).open(newline="") as f:
                rows = list(csv.DictReader(f))
            self.assertEqual([int(r["instance"]) for r in rows], [385, 388, 400, 416, *range(486, 1001)])
            return {int(r["instance"]): r for r in rows}

        pilot = load("screening-pilot.csv")
        final = load("screening.csv")
        self.assertEqual({i for i, r in pilot.items() if r["first_change"]},
                         {400, 416, 524, 558, 642, 866, 875, 953})
        self.assertEqual({i for i, r in pilot.items() if int(r["worse_prefixes"])},
                         {524, 558, 642, 866, 953})
        self.assertEqual({i for i, r in final.items() if r["first_change"]}, {400, 416})
        for i, row in final.items():
            self.assertEqual(row["worse_prefixes"], "0")
            if i in (400, 416):
                self.assertEqual(row, pilot[i])
                self.assertEqual((row["first_change"], row["cap"]), ("269", "2048"))
            else:
                self.assertEqual(row["cap"], "269")
                self.assertEqual(row["previous_gap"], row["current_gap"])

    def test_preserved_screen_cases_through_scaled_cap(self):
        path = ARCHIVE.with_name("protected.csv.gz")
        runs = validation_runs(path, dimensions=(640,), functions=(16,),
                               instances=(524, 558, 642, 866, 875, 953))
        self.check_repeats(path, runs, 2)
        self.assert_preserved(*runs)
        self.assertTrue(all(r["better_prefixes"] == "0" for r in runs[1].values()))

    def test_native_replays(self):
        files = [ARCHIVE.with_name(name) for name in ("overhead.csv", "overhead-repeat.csv")]
        self.assertEqual(len(list(overhead(*files))), 12)
        short = ARCHIVE.with_name("overhead-short.csv")
        self.assertEqual(len(list(overhead(short, batch_size=5))), 12)

    def test_seven_misses_and_extended_weierstrass_study(self):
        root = ARCHIVE.parent / "wide"
        with redirect_stdout(io.StringIO()):
            previous, current = wide.study(root)
            wide.timing(root, (previous, current))
        self.assert_preserved(previous, current)
        self.assertEqual(len(current), 2200)
        self.assertEqual([len(wide.missed(r, False)) for r in (previous, current)], [35, 24])
        self.assertEqual([len(wide.missed(r, True)) for r in (previous, current)], [5, 4])
        calls = [int(current[640, 16, i]["n50"]) for i in wide.MISSES]
        self.assertEqual(calls, [625, 894, 979, 744, 608, 945, 894])
        improved = {k[2] for k, r in current.items() if int(r["better_prefixes"])}
        self.assertEqual(improved, set(wide.MISSES) | {519, 521, 527, 554, 576, 787})
        self.assertEqual(sum(int(r["better_prefixes"]) for r in current.values()), 20920)
        self.assertEqual(wide.unconditional(root / "unconditional.csv.gz", (previous, current)),
                         (23, 6, 6708))
        for k in current:
            if k[2] in wide.FRESH or k[0] == 320:
                self.assertEqual(wide.results(previous[k]), wide.results(current[k]))

    def test_fixed_misses_and_two_fresh_blocks(self):
        root = ARCHIVE.parent / "continuation"
        with redirect_stdout(io.StringIO()):
            wide.controls(root, continuation.PRIOR)
            runs, losses = continuation.study(root)
            continuation.timing(root, runs, losses)
        before, after = runs
        self.assert_preserved(*runs)
        self.assertEqual(len(after), 2400)
        self.assertEqual(len(losses), 24)
        self.assertEqual({i for d, _, i in losses if d == 320}, {975, 981})
        self.assertEqual({k for k, r in after.items() if int(r["better_prefixes"])}, losses)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 36015)
        self.assertEqual(max(int(after[k]["n50"]) for k in losses), 962)
        self.assertEqual(wide.missed(after, False), {(640, 16, 1101), (640, 16, 1129)})
        self.assertEqual(wide.missed(before, False), losses | wide.missed(after, False))
        self.assertFalse(wide.missed(after, True))

    def test_two_stalls_and_unseen_cases(self):
        with redirect_stdout(io.StringIO()):
            runs, misses, broad = stalls.audit(stalls.ROOT)
        before, after = runs
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 2600)
        self.assertEqual({k for k, r in after.items() if int(r["better_prefixes"])}, misses)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 3191)
        self.assertEqual([int(after[k]["n50"]) for k in sorted(misses)], [846, 860])
        remaining = {(320, 16, 1297)} | {(640, 16, i) for i in (1202, 1203, 1209)}
        self.assertEqual(wide.missed(before, False), remaining | misses)
        self.assertEqual(wide.missed(after, False), remaining)
        self.assertEqual(wide.missed(after, True), {(320, 16, 1297)})
        for key in after.keys() - misses:
            self.assertEqual(wide.results(before[key]), wide.results(after[key]), key)
        self.assertEqual(broad, {"early": (83, 83, 77, 38259, 16, 0),
                                 "late": (8, 8, 2, 305, 0, 0)})

    def test_plateau_and_three_late_hits(self):
        with redirect_stdout(io.StringIO()):
            runs, misses = plateau.audit(plateau.ROOT)
        before, after = runs
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 2800)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 4_300_800)
        self.assertEqual([before[k]["n50"] for k in sorted(misses)], ["", "1033", "1033", "1033"])
        self.assertFalse(misses & wide.missed(after, False))
        self.assertEqual([after[k]["n50"] for k in sorted(misses)], ["455", "744", "743", "625"])
        self.assertEqual([int(after[k]["better_prefixes"]) for k in sorted(misses)],
                         [943, 1912, 1884, 1906])
        for key in after.keys() - misses:
            self.assertEqual(wide.results(before[key]), wide.results(after[key]), key)
            self.assertEqual(int(after[key]["better_prefixes"]), 0, key)
        self.assertLessEqual(wide.missed(after, False), wide.missed(before, False) - misses)
        self.assertLessEqual(wide.missed(after, True), wide.missed(before, True) - misses)

    def test_five_late_hits_and_unseen_cases(self):
        with redirect_stdout(io.StringIO()):
            runs, misses = turns.audit(turns.ROOT)
        before, after = runs
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 3400)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 5_222_400)
        self.assertEqual([int(before[k]["n50"]) for k in sorted(misses)],
                         [1098, 1118, 1084, 1149, 1050])
        for key in misses:
            self.assertLessEqual(int(after[key]["n50"]), 1024, key)
            self.assertGreater(int(after[key]["better_prefixes"]), 0, key)
        self.assertEqual([int(after[k]["n50"]) for k in sorted(misses)], [860, 812, 710, 894, 693])
        self.assertEqual(after[640, 16, 1446]["better_prefixes"], "0")
        self.assertEqual(after[640, 16, 1493]["n50"], "795")
        self.assertEqual(after[640, 16, 1535]["n50"], "979")
        self.assertLessEqual(wide.missed(after, False), wide.missed(before, False) - misses)
        self.assertLessEqual(wide.missed(after, True), wide.missed(before, True))

    def test_eight_late_hits_and_unseen_cases(self):
        with redirect_stdout(io.StringIO()):
            runs, misses = recall.audit(recall.ROOT)
        before, after = runs
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 3600)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 5_529_600)
        self.assertEqual([int(before[k]["n50"]) for k in sorted(misses)],
                         [1030, 1033, 1050, 1084, 1047, 1081, 1067, 1200])
        self.assertEqual([int(after[k]["n50"]) for k in sorted(misses)],
                         [877, 795, 829, 948, 877, 911, 761, 945])
        self.assertEqual(sum(int(after[k]["better_prefixes"]) for k in misses), 12_265)
        for key in misses:
            self.assertLessEqual(int(after[key]["n50"]), 1024, key)
            self.assertGreater(int(after[key]["better_prefixes"]), 0, key)
        self.assertLessEqual(wide.missed(after, False), wide.missed(before, False) - misses)
        self.assertLessEqual(wide.missed(after, True), wide.missed(before, True))

    def test_four_delayed_starts_and_unseen_cases(self):
        with redirect_stdout(io.StringIO()):
            runs, misses = rebound.audit(rebound.ROOT)
        before, after = runs
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 3800)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 5_836_800)
        self.assertEqual([int(before[k]["n50"]) for k in sorted(misses)],
                         [1149, 1132, 1047, 1081])
        self.assertEqual([int(after[k]["n50"]) for k in sorted(misses)], [826, 809, 894, 979])
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 6018)
        scaled = {(320, 16, i) for i in (1822, 1845)}
        fixed = scaled | {(640, 16, i) for i in (1830, 1849, 1850, 1858)}
        self.assertEqual(wide.missed(after, False), fixed)
        self.assertEqual(wide.missed(before, False), fixed | misses)
        for run in runs:
            self.assertEqual(wide.missed(run, True), scaled)

    def test_sparse_and_delayed_starts_with_new_holdout(self):
        with redirect_stdout(io.StringIO()):
            (before, after), misses = rescue.audit(rescue.ROOT)
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 4400)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 6_758_400)
        self.assertEqual([before[k]["n50"] for k in sorted(misses)],
                         ["", "", "1098", "1098", "1081", "1047"])
        self.assertEqual([int(after[k]["n50"]) for k in sorted(misses)],
                         [485, 519, 911, 843, 894, 809])
        improved = {k for k, r in after.items() if int(r["better_prefixes"])}
        self.assertEqual(improved, misses | {(640, 16, 230), (640, 16, 1906)})
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 10_926)
        self.assertEqual(wide.missed(before, False) - wide.missed(after, False),
                         misses | {(640, 16, 1906)})
        self.assertEqual(wide.missed(after, True),
                         {(320, 16, i) for i in (1916, 2000, 2068)} | {(640, 16, 2126)})
        self.assertEqual(len(wide.missed(after, False)), 14)
        for run in (before, after):
            held = {k: r for k, r in run.items() if k[2] >= rescue.FRESH.start}
            self.assertEqual(wide.missed(held, False), {(640, 16, i) for i in (2111, 2126, 2187)})

    def test_four_stalls_and_ten_late_hits(self):
        with redirect_stdout(io.StringIO()):
            (before, after), misses = sweep.audit(sweep.ROOT)
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 4600)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 7_065_600)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 27_179)
        self.assertEqual(sum(int(r["better_prefixes"]) > 0 for r in after.values()), 19)
        self.assertEqual({k for k in misses if not before[k]["n50"]},
                         {(320, 16, i) for i in (1916, 2000, 2068)} | {(640, 16, 2126)})
        self.assertEqual([int(after[k]["n50"]) for k in sorted(misses)],
                         [551, 498, 583, 843, 928, 758, 557, 979, 928, 758, 945, 826, 508, 962])
        self.assertEqual(wide.missed(after, False), {(640, 16, i) for i in (2271, 2277)})
        self.assertFalse(wide.missed(after, True))
        self.assertEqual(after[640, 16, 843]["n50"], "928")
        self.assertEqual(after[640, 16, 843]["better_prefixes"], "0")
        self.assertEqual(after[640, 16, 2286]["n50"], "826")
        self.assertEqual(before[640, 16, 2286]["n50"], "1030")

    def test_sparse_fits_after_recent_local_records(self):
        with redirect_stdout(io.StringIO()):
            (before, after), losses = twins.audit(twins.ROOT)
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 4_800)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 7_372_800)
        self.assertEqual(losses, {(640, 16, i) for i in (2271, 2277)})
        self.assertEqual([(int(before[k]["n50"]), int(after[k]["n50"])) for k in sorted(losses)],
                         [(1118, 693), (1101, 829)])
        self.assertEqual({k: int(r["better_prefixes"]) for k, r in after.items()
                          if int(r["better_prefixes"])}, {k: 1900 for k in losses})
        for scaled in (False, True):
            self.assertEqual(wide.missed(after, scaled), {(640, 16, 2347)})
        for i in (2059, 2089):
            k = 640, 16, i
            self.assertEqual(wide.results(before[k]), wide.results(after[k]))

    def test_corner_probe_survives_a_stall(self):
        with redirect_stdout(io.StringIO()):
            (before, after), losses = ninth.audit(ninth.ROOT)
        self.assert_preserved(before, after)
        self.assertEqual(losses, {(640, 16, 2347)})
        self.assertEqual(len(after), 5_000)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 7_680_000)
        self.assertEqual({k: int(r["better_prefixes"]) for k, r in after.items()
                          if int(r["better_prefixes"])}, {(640, 16, 2347): 1918})
        self.assertEqual(after[640, 16, 2347]["n50"], "570")
        self.assertEqual(wide.missed(after, False),
                         {(640, 16, i) for i in (2409, 2454, 2457, 2459)})
        self.assertFalse(wide.missed(after, True))

    def test_corner_review_requires_a_downhill_peak(self):
        with redirect_stdout(io.StringIO()):
            before, after = ninth.followup(ninth.ROOT)
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 230)
        self.assertEqual({k: int(r["better_prefixes"]) for k, r in after.items()
                          if int(r["better_prefixes"])},
                         {(640, 16, 12850): 1911, (640, 16, 13950): 1920})
        self.assertEqual(wide.results(after[640, 16, 13788]), wide.results(before[640, 16, 13788]))
        self.assertEqual(after[640, 16, 12850]["n50"], "740")
        self.assertEqual(after[640, 16, 13950]["n50"], "825")
        self.assertFalse(wide.missed(after, True))

    def test_deferred_and_delayed_fits_preserve_every_prior_target(self):
        with redirect_stdout(io.StringIO()):
            (before, after), losses = fourlate.audit(fourlate.ROOT)
        self.assert_preserved(before, after)
        self.assertEqual(len(after), 5_200)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 7_987_200)
        self.assertEqual(losses, {(640, 16, i) for i in (2409, 2454, 2457, 2459)})
        self.assertEqual([(int(before[k]["n50"]), int(after[k]["n50"])) for k in sorted(losses)],
                         [(1101, 709), (1115, 928), (1118, 778), (1047, 894)])
        self.assertEqual({k: int(r["better_prefixes"]) for k, r in after.items()
                          if int(r["better_prefixes"])},
                         {k: count for k, count in zip(sorted(losses), (1914, 1461, 1832, 1461))})
        self.assertEqual(wide.missed(after, False),
                         {(640, 16, i) for i in (2506, 2527, 2550, 2554)})
        self.assertFalse(wide.missed(after, True))
        self.assertEqual(after[640, 16, 2347]["n50"], "570")
        with redirect_stdout(io.StringIO()):
            old, new = fourlate.extensions(fourlate.ROOT, (before, after))
        self.assert_preserved(old, new)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in new.values()), 14_860)

    def test_sweep_and_joint_probes_keep_all_earlier_progress(self):
        with redirect_stdout(io.StringIO()):
            runs, losses = crossing.audit(crossing.ROOT)
            extended = crossing.extensions(crossing.ROOT, runs)
        before, after = runs
        self.assert_preserved(*runs)
        self.assert_preserved(*extended)
        self.assertEqual(len(after), 5_400)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 8_294_400)
        self.assertEqual(losses, {(640, 16, i) for i in (2506, 2527, 2550, 2554)})
        self.assertEqual([(int(before[k]["n50"]), int(after[k]["n50"])) for k in sorted(losses)],
                         [(1149, 945), (1098, 911), (1098, 698), (1084, 761)])
        self.assertEqual({k: int(r["better_prefixes"]) for k, r in after.items()
                          if int(r["better_prefixes"])},
                         dict(zip(sorted(losses), (1461, 1495, 1772, 1781), strict=True)))
        self.assertEqual(wide.missed(after, False), {(640, 16, i) for i in (2622, 2631)})
        self.assertFalse(wide.missed(after, True))
        self.assertEqual(sum(int(r["better_prefixes"]) for r in extended[1].values()), 14_701)

    def test_reconsidered_switch_preserves_full_paths_and_previous_hits(self):
        with redirect_stdout(io.StringIO()):
            runs = reconsider.audit()
            extended = reconsider.extensions(reconsider.ROOT)
        self.assert_preserved(*runs)
        self.assert_preserved(*extended)
        before, after = runs
        self.assertEqual(len(after), 6_200)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 9_523_200)
        changes = {k: int(r["n50"]) for k, r in after.items() if int(r["better_prefixes"])}
        self.assertEqual(changes, {
            (320, 16, 20107): 509, (320, 16, 20187): 468,
            (640, 16, 20112): 800, (640, 16, 20132): 843,
            (640, 16, 2622): 826, (640, 16, 2631): 962,
        })
        self.assertEqual(wide.missed(before, False) - wide.missed(after, False), changes.keys())
        self.assertFalse(wide.missed(after, True))
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 8_103)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in extended[1].values()), 22_439)
        self.assertEqual(extended[1][640, 16, 20088]["n50"], "1047")

    def test_wide_reviews_recover_all_fourteen_without_delaying_previous_hits(self):
        with redirect_stdout(io.StringIO()):
            before, after = range14.audit()
            extended = range14.extensions(range14.ROOT, (before, after))
        self.assert_preserved(before, after)
        self.assert_preserved(*extended)
        self.assertEqual(len(after), 6_600)
        changes = {k for k, row in after.items() if int(row["better_prefixes"])}
        self.assertEqual(changes, range14.MISSES)
        self.assertEqual(wide.missed(before, False) - wide.missed(after, False), changes)
        self.assertEqual(wide.missed(after, False), {(640, 16, i) for i in
                                                   (2806, 2807, 2869, 20328, 20363)})
        self.assertFalse(wide.missed(after, True))
        self.assertEqual(sum(int(after[k]["n50"]) for k in changes), 11_379)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 23_667)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in extended[1].values()), 52_339)

    def test_five_recoveries_preserve_previous_hits_and_unseen_results(self):
        with redirect_stdout(io.StringIO()):
            before, after = horizon5.audit()
            extended = range14.extensions(horizon5.ROOT, (before, after), reader=horizon5.read)
        follow_up = horizon5.read(horizon5.ROOT, "extension-fresh")
        self.assert_preserved(before, after)
        self.assert_preserved(*extended)
        self.assert_preserved(*follow_up)
        self.assertEqual(len(after), 7_000)
        changes = {k: int(row["n50"]) for k, row in after.items() if int(row["better_prefixes"])}
        self.assertEqual(changes, {
            (640, 16, 2806): 608, (640, 16, 2807): 828, (640, 16, 2869): 877,
            (640, 16, 20328): 800, (640, 16, 20363): 877,
        })
        self.assertEqual(wide.missed(before, False) - wide.missed(after, False), changes.keys())
        self.assertEqual(wide.missed(after, False), {(640, 16, i) for i in horizon5.FOLLOW_UP})
        self.assertEqual(wide.missed(after, True), {(640, 16, 20445)})
        self.assertEqual(wide.missed(follow_up[1], True), {(640, 16, 20445)})
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 10_752_000)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 8_487)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in extended[1].values()), 18_727)
        self.assertFalse(any(int(r["better_prefixes"]) for r in follow_up[1].values()))

    def test_seven_recoveries_keep_both_rejected_pilot_cases_unchanged(self):
        with redirect_stdout(io.StringIO()):
            before, after = trough7.audit()
            extended = range14.extensions(trough7.ROOT, (before, after), reader=trough7.read)
        self.assert_preserved(before, after)
        self.assert_preserved(*extended)
        self.assertEqual(len(after), 7_800)
        changes = {k: int(row["n50"]) for k, row in after.items() if int(row["better_prefixes"])}
        self.assertEqual(changes, {
            (640, 16, 2919): 860, (640, 16, 2956): 642, (640, 16, 2986): 710,
            (640, 16, 20414): 642, (640, 16, 20433): 778, (640, 16, 20445): 472,
            (640, 16, 20487): 710,
        })
        self.assertEqual(wide.missed(before, False) - wide.missed(after, False), changes.keys())
        self.assertEqual(wide.missed(before, True) - wide.missed(after, True), {(640, 16, 20445)})
        self.assertEqual(wide.missed(after, True), {(320, 16, 20670)})
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 11_980_800)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in after.values()), 12_606)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in extended[1].values()), 26_942)
        for instance in (3038, 3056):
            row = extended[1][640, 16, instance]
            self.assertEqual((row["calls"], int(row["better_prefixes"])), ("4096", 0))
        for name in ("extra320", "extra640"):
            follow_up = trough7.read(trough7.ROOT, name)
            self.assert_preserved(*follow_up)
            self.assertFalse(any(int(r["better_prefixes"]) for r in follow_up[1].values()))

    def test_eight_recoveries_and_earlier_window_controls(self):
        with redirect_stdout(io.StringIO()):
            before, after = bend8.audit()
            extended = range14.extensions(bend8.ROOT, (before, after), reader=bend8.read)
        self.assert_preserved(before, after)
        self.assert_preserved(*extended)
        self.assertEqual(len(after), 8_200)
        self.assertEqual(wide.missed(after, False), {(640, 16, i) for i in bend8.FOLLOW_UP})
        self.assertEqual(wide.missed(after, True), {(640, 16, 20776)})
        follow_up = bend8.read(bend8.ROOT, "extra640")
        self.assert_preserved(*follow_up)
        self.assertEqual(wide.missed(follow_up[1], True), {(640, 16, 20776)})
        hits = {key: int(after[key]["n50"]) for key in bend8.MISSES}
        self.assertEqual(hits, {
            (320, 16, 20670): 315, (640, 16, 3117): 710, (640, 16, 3134): 693,
            (640, 16, 3182): 809, (640, 16, 20509): 761, (640, 16, 20527): 812,
            (640, 16, 20571): 894, (640, 16, 20648): 863,
        })
        self.assertEqual(wide.missed(before, False) - wide.missed(after, False), hits.keys())
        self.assertEqual(wide.missed(before, True) - wide.missed(after, True), {(320, 16, 20670)})
        self.assertEqual(sum(hits.values()), 5_857)
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 12_595_200)
        self.assertEqual(sum(int(after[k]["better_prefixes"]) for k in hits), 13_343)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in extended[1].values()), 30_751)
        self.assertEqual(len(extended[1]), 40)
        for key in ((320, 16, 861), (640, 16, 1830)):
            self.assertEqual(int(extended[1][key]["better_prefixes"]), 0)

    def test_six_recoveries_and_repeated_corner_setbacks(self):
        with redirect_stdout(io.StringIO()):
            before, after = ridge6.audit()
            extended = range14.extensions(ridge6.ROOT, (before, after), reader=ridge6.read)
        self.assert_preserved(before, after)
        self.assert_preserved(*extended)
        self.assertEqual(len(after), 8_600)
        self.assertEqual(wide.missed(after, False), {(640, 16, i) for i in ridge6.FOLLOW_UP})
        self.assertFalse(wide.missed(after, True))
        self.assert_preserved(*ridge6.read(ridge6.ROOT, "extra640"))
        hits = {key: int(after[key]["n50"]) for key in ridge6.MISSES}
        self.assertEqual(hits, {
            (640, 16, 3202): 826, (640, 16, 3237): 877, (640, 16, 3297): 557,
            (640, 16, 20763): 659, (640, 16, 20776): 536, (640, 16, 20799): 574,
        })
        self.assertEqual(sum(hits.values()), 4_029)
        self.assertEqual(wide.missed(before, False) - wide.missed(after, False), hits.keys())
        self.assertEqual(wide.missed(before, True) - wide.missed(after, True), {(640, 16, 20776)})
        self.assertEqual(sum(int(r["calls"]) for r in after.values()), 13_209_600)
        self.assertEqual(sum(int(after[k]["better_prefixes"]) for k in hits), 10_561)
        self.assertEqual(len(extended[1]), 48)
        self.assertEqual(sum(int(r["better_prefixes"]) for r in extended[1].values()), 22_849)
        for key in ((640, 16, 2045), (640, 16, 2205), (320, 16, 20670)):
            self.assertEqual(int(extended[1][key]["better_prefixes"]), 0)

    def test_wide_study_controls(self):
        with redirect_stdout(io.StringIO()):
            wide.controls(ARCHIVE.parent / "wide")


if __name__ == "__main__":
    unittest.main()
