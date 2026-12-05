"""Regenerate every saved-canary proof and its linked normal-branch theorem."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import Image, require
from norito import sha, write_json
from release import (
    guard_indirect, guard_indirect_digest, guard_indirect_final, guard_indirect_init,
    guard_indirect_normal, guard_indirect_package, guard_indirect_reload,
    guard_indirect_sha, guard_indirect_sha_fixtures, guard_indirect_text, guard_indirect_unit,
)


def run(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    families = {
        "frame": guard_indirect.frame_fixtures, "init": guard_indirect_init.run,
        "final": guard_indirect_final.run, "digest": guard_indirect_digest.run,
        "text": guard_indirect_text.run, "update": guard_indirect_sha.run,
        "sha_fixtures": guard_indirect_sha_fixtures.run, "units": guard_indirect_unit.run,
    }
    require(families.keys() == guard_indirect_package.GROUPS.keys(), "missing guard proof family")
    with tempfile.TemporaryDirectory(dir=out, prefix=".checking-") as temp:
        stage = Path(temp)/"proofs"
        stage.mkdir()
        groups = {name: stage/name for name in families}
        with ThreadPoolExecutor(max_workers=3) as pool:
            jobs = [pool.submit(verify, image, core, groups[name]) for name,verify in families.items()]
            reload = pool.submit(guard_indirect_reload.run, image, core, stage/"reload")
            for job in jobs:
                job.result()
            reload.result()
        bodies = guard_indirect_package.run(image, core, stage/"bodies", groups)
        branches = guard_indirect_normal.run(image, core, stage/"normal", groups, stage/"reload")
        require(bodies["image_sha256"] == branches["image_sha256"] == sha(image.data), "mixed guard images")
        index = {(r["name"],r["check"]) for r in bodies["entries"]}
        require(index == {(r["name"],r["check"]) for r in branches["entries"]}, "unmatched guard epilogues")
        archive = Path(tempfile.mkdtemp(dir=out,prefix="proofs-"))
        report = {
            "proof_directory":archive.name, "image_sha256":bodies["image_sha256"],
            "guarded_routines":len(index), "linked_instructions":bodies["linked_words"],
            "body_claims":bodies["body_claims"], "inventory_claims":bodies["inventory_claims"],
            "normal_branch_variants":sum(len(r["theorems"]) for r in branches["entries"]),
            "assumptions":branches["assumptions"],
        }
        write_json(stage/"guards.json",report)
        stage.replace(archive)
        write_json(out/"guards.json",report)
    return report


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("image","core","out"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    result=run(Image(args.image),json.loads(args.core.read_bytes()),args.out)
    print(f"Proved the normal guard exit of all {result['guarded_routines']} guarded routines")
