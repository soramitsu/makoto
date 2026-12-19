#!/usr/bin/env python3
"""Recheck two retained and two new grouped studies without running timed code.

The two new links per driver can have different build metadata. Require
the same sections, fixups, entry point and actual wrapper call as the
previously qualified links. Require all 144 rotations to be distinct.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import vector_studies as studies
else:
    import vector_studies as studies

require, blocked, q = studies.require, studies.blocked, studies.q
NAMES = ("original", "repeat", "fresh", "fresh_repeat")
REPLICA_IMAGES = [
    dict(chain="9a8e809ff5d8b021f09b92a7b9f756ba74459a2e5d768944a17fed107f747d86",
         slices="aa904bd1de98c41a569d436c7565f5995b9b1fc703ebc81cce30153e0cbefcc9"),
    dict(chain="9933ee5842fb205ab4e1a9cd8f66b17e9e79e8ee64c7e41dd655eece68fe51d4",
         slices="4b42e7113437ac7ec304fd2f3c40bbb6a2132ec25d4fc0be51d2b1bd494caca7"),
]
CLOCKS = (*studies.CLOCKS.values(),
          "d8fe410fca9397f6573b2c375d8e964b07167fff40074590a3198c2d555fde99",
          "5e12de5046b75ae900acfce758cb430d4404321d06a9daf2fadf2e7c36b7d68c")


def compare_builds(evidence, study):
    reports, bindings = [], []
    for i, suffix in enumerate(("", "-rebuild")):
        previous = evidence/("niuepay-vector"+suffix)
        current = study.with_name(study.name+suffix)
        images, links = {}, {}
        for kind in ("slices", "chain"):
            report = q.verify.compare_images(previous/kind/"measure", current/kind/"measure")
            require(report["image_sha256"] == studies.IMAGES[i][kind] and report["sections"] == 16,
                    "unqualified reference link")
            links[kind] = report
            images[kind] = report["rebuild_sha256"]
        reports.append(links)
        bindings.append(images)
    return reports, bindings


def failures(blocks):
    """Show every missed condition even when the joint score is 36."""
    misses = {}
    for name, row in blocks.items():
        failed = [k for k in ("pooled", "balanced", "cpu_balanced") if not row[k]]
        for clock in ("wall", "cpu"):
            for order in ("makoto_first", "rust_first"):
                if not 1 < row["diagnostic"][clock][order] < float("inf"):
                    failed.append(clock+"."+order)
        if failed:
            misses[name] = failed
    return misses


def replay(evidence, study, output):
    retained = study is None
    if retained:
        study = evidence/"niuepay-continuous"
    links, images = compare_builds(evidence, study)
    if retained:
        require(images == REPLICA_IMAGES, "different retained replication links")
    prior, blocks, summaries = set(), {}, {}
    old = [evidence/("niuepay-"+label) for label in studies.CLOCKS]
    for i, root in enumerate([*old, study, study.with_name(study.name+"-repeat")]):
        label = NAMES[i]
        run = blocked.compare(evidence, root, prior_windows=prior)
        summary = studies.validate(run, images=studies.IMAGES if i < 2 else images)
        if retained or i < 2:
            require(summary["identity"] == CLOCKS[i], "different clocks for "+label)
        if i % 2:
            require(first == run["builds"], "different builds in repeat")
        else:
            first = run["builds"]
        bad = failures(run["blocks"])
        require(blocked.consistent(run) == (not bad), "inconsistent order gate")
        summaries[label] = dict(summary, strict=36-len(bad), strict_misses=bad)
        blocks.update({label+"/"+k: row for k, row in run["blocks"].items()})
        q.write(output/(label+".json"), run)
    require(len(prior) == len(blocks) == 144, "missing or reused rotation")
    workloads = {k: studies.summarize({n: v for n, v in blocks.items() if n.endswith("/"+k)})
                 for k in studies.consistency.gate.WORKLOADS}
    all_misses = failures(blocks)
    result = dict(links=links, studies=summaries, overall=studies.summarize(blocks),
                  workloads=workloads, strict=144-len(all_misses), consistent=not all_misses)
    q.write(output/"summary.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "output"):
        parser.add_argument("--"+name, type=Path, required=True)
    parser.add_argument("--study", type=Path,
                        help="use a new pair of studies in place of the retained replication")
    args = parser.parse_args()
    args.output.mkdir()
    report = replay(**vars(args))
    print(json.dumps(report, indent=2, allow_nan=False))
    if not report["consistent"]:
        raise SystemExit(2)
