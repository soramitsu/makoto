"""Check a base-only change between two verified archives of the same Ukehi source."""
import argparse
import copy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

import direct_closure as closure
import receipt_identity as identity
import recursive_domains as modules
import statement_syntax


def observe(harness, test, package, archive, output):
    env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(package), MAKOTO_AUDIT_ARCHIVE=str(archive),
               MAKOTO_AUDIT_TRACE=str(output))
    subprocess.run([harness, "--exact", test, "--ignored"], env=env, check=True)


def archive(path):
    raw = path.read_bytes()
    manifest = json.loads(raw)
    objects = path.with_suffix(".evidence")
    return manifest, lambda key: (objects/key).read_bytes(), sha256(raw).hexdigest()


def prefix(base):
    identity.file_key(base)
    return b'{"base":' + identity.canonical(base) + b','


def replacement(old, new, old_prefix, new_prefix):
    if not old.startswith(old_prefix) or new_prefix + old[len(old_prefix):] != new:
        raise ValueError("evidence differs outside the first base member")


def direct_graphs(path):
    with path.open() as stream:
        records = [json.loads(line) for line in stream]
    by_id = {r["id"]: r for r in records}
    if len(by_id) != len(records):
        raise ValueError("duplicate direct observer record")
    return by_id


def same_graph(old, new, left, right):
    if ((old["id"], old["evidence"]) != (left["id"], left["evidence"])
            or (new["id"], new["evidence"]) != (right["id"], right["evidence"])):
        raise ValueError("graph belongs to another released obligation")
    if old["graph"] != new["graph"]:
        raise ValueError("observed direct graphs differ")


def mutations(old, new, a, b, lhs, rhs, ob, other):
    def rejected(why, run):
        try:
            run()
        except ValueError as err:
            if str(err) == why:
                return
            raise
        raise ValueError("accepted a mutated transfer input")
    rejected("evidence differs outside the first base member", lambda: replacement(old, new+b" ", a, b))
    rejected("evidence differs outside the first base member", lambda: replacement(old, old, a, b))
    changed = copy.deepcopy(rhs)
    changed["graph"]["roots"][-1][1] = not changed["graph"]["roots"][-1][1]
    rejected("observed direct graphs differ", lambda: same_graph(lhs, changed, ob, other))
    changed = copy.deepcopy(rhs)
    changed["graph"]["branches"][0][0][0] = "0"
    rejected("observed direct graphs differ", lambda: same_graph(lhs, changed, ob, other))


def prefix_proof(old, new, a, b):
    def lean_bytes(bs):
        return "[" + ",".join(map(str, bs)) + "]"
    return f"""import audit.NativeProof.Axioms
import audit.NativeProof.DirectClosureBase
open NativeProof EvidenceReplay EvidenceWire DirectClosureReceipt DirectClosureBase
namespace SignedBase
def before : Bytes := {lean_bytes(bytes.fromhex(identity.file_key(old)))}
def afterBase : Bytes := {lean_bytes(bytes.fromhex(identity.file_key(new)))}
def beforePrefix : Bytes := {lean_bytes(a)}
def afterPrefix : Bytes := {lean_bytes(b)}
theorem originalPrefix : leading before = beforePrefix := by decide +kernel
theorem replacementPrefix : leading afterBase = afterPrefix := by decide +kernel
theorem equalWidths : (leading afterBase).length = (leading before).length := by
  rw [originalPrefix, replacementPrefix]
  decide
def expected (id : String) (digest : Bytes) : Expected := ⟨EvidenceSource.profile,before,id,digest⟩
def targetBytes (bs : Bytes) : Bytes := afterPrefix ++ bs.drop beforePrefix.length

theorem packed_transfer (id : String) (digest bytes : Bytes)
    (packed : canonical (certificate (expected id digest)) = some bytes) :
    canonical (certificate {{expected id digest with base := afterBase}}) = some (targetBytes bytes) := by
  have transfer := canonical_other (expected id digest) afterBase bytes equalWidths packed
  simpa only [replaceBase, expected, originalPrefix, replacementPrefix, targetBytes] using transfer

theorem receipt_transfer (backend : Matrix → Weights → Bool) (ps : List Form) (g : Form) (w : Nat)
    (id : String) (digest bytes : Bytes) (dg : digest.length = 32)
    (packed : canonical (certificate (expected id digest)) = some bytes)
    (ok : replayWith backend ps g w (expected id digest) bytes = some ()) :
    replayWith backend ps g w {{expected id digest with base := afterBase}} (targetBytes bytes) = some () := by
  have transfer := replay_other backend ps g w (expected id digest) afterBase bytes
    (by change before.length = 32; decide) dg (by decide) equalWidths packed ok
  simpa only [replaceBase, expected, originalPrefix, replacementPrefix, targetBytes] using transfer

run_cmd checkNativeProofAxioms `SignedBase.originalPrefix
run_cmd checkNativeProofAxioms `SignedBase.replacementPrefix
run_cmd checkNativeProofAxioms `SignedBase.equalWidths
run_cmd checkNativeProofAxioms `SignedBase.packed_transfer
run_cmd checkNativeProofAxioms `SignedBase.receipt_transfer
end SignedBase
"""


def compare(old, new, lhs, rhs):
    left, load_left, _ = old
    right, load_right, _ = new
    a, b = prefix(left["base"]), prefix(right["base"])
    if a == b or len(a) != len(b):
        raise ValueError("expected two distinct equal-width replay base prefixes")
    for key in ("sources", "core", "definitions", "assumptions"):
        if left[key] != right[key]:
            raise ValueError(f"source or assumption change in {key}")
    fallback = 0
    direct = len(lhs)
    for ob, other in zip(left["obligations"], right["obligations"], strict=True):
        if {k:v for k,v in ob.items() if k != "evidence"} != {k:v for k,v in other.items() if k != "evidence"}:
            raise ValueError(f"changed source obligation {ob['id']}")
        src = load_left(identity.file_key(ob["evidence"]))
        dst = load_right(identity.file_key(other["evidence"]))
        replacement(src, dst, a, b)
        cert = json.loads(src)
        if cert["translation"] != "direct":
            continue
        name = ob["id"]
        x, y = lhs.pop(name), rhs.pop(name)
        same_graph(x, y, ob, other)
        g = x["graph"]
        if g["branches"] != [[["-1", *(["0"] * len(g["columns"]))]]]:
            continue
        expected = {"profile":identity.PROFILE, "id":name, "goal":ob["goal"], "base":left["base"],
                    "translation":"direct", "weights":[[1]]}
        if src != identity.canonical(expected) or dst != identity.canonical(dict(expected,base=right["base"])):
            raise ValueError(f"unexpected canonical fallback shape for {name}")
        if fallback == 0:
            mutations(src, dst, a, b, x, y, ob, other)
        fallback += 1
    if lhs or rhs or fallback == 0:
        raise ValueError("unmatched direct graphs or empty fallback corpus")
    return direct, fallback, a, b


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--package", type=Path, required=True)
    cli.add_argument("--from-archive", type=Path, required=True, help="archive with previously checked fallback receipts")
    cli.add_argument("--to-archive", type=Path, required=True)
    cli.add_argument("--harness", type=Path, required=True, help="compiled Kamotsu test harness with both observers")
    cli.add_argument("--lean-path", type=Path, default=identity.dag.FORMAL/".lake/build/lib/lean")
    cli.add_argument("--save-prefix-proof", type=Path, help="retain the checked two-prefix Lean module")
    args = cli.parse_args()
    package, start, finish, harness, lean_path = [
        p.resolve(strict=True) for p in (args.package,args.from_archive,args.to_archive,args.harness,args.lean_path)]
    old, new = archive(start), archive(finish)
    with tempfile.TemporaryDirectory(prefix="makoto-direct-base-") as tmp:
        work = Path(tmp).resolve()
        observe(harness, statement_syntax.OBSERVER, package, start, work/"syntax")
        raw = json.loads((work/"syntax").read_bytes())
        # Independently print every raw goal. The ordered statements and definitions are
        # then authenticated under each archive's own toolchain and evidence addresses.
        statement_syntax.audit(raw, start, lean_path, work)
        source = {"definitions":raw["definitions"], "statements":[(g[0],g[4]) for g in raw["goals"]]}
        size = identity.check(new[0], source, new[1])
        observe(harness, closure.OBS, package, start, work/"old")
        observe(harness, closure.OBS, package, finish, work/"new")
        direct, fallback, a, b = compare(old, new, direct_graphs(work/"old"), direct_graphs(work/"new"))
        proof = prefix_proof(old[0]["base"], new[0]["base"], a, b)
        lean = Path(subprocess.check_output(["lake","env","which","lean"],cwd=identity.dag.FORMAL,text=True).strip()).parent
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(work,lean_path,identity.dag.FORMAL/".lake/build/lib/lean"))))
        modules.run_module(lean, env, work, "SignedBase", proof)
        if args.save_prefix_proof:
            args.save_prefix_proof.write_text(proof)
    print(f"{old[2]} to {new[2]}: {size} ordered source identities and byte replacements, "
          f"{direct} identical direct graphs, {fallback} canonical fallbacks. Two {len(a)}-byte prefix "
          "equalities, the specialized transfer theorems and four negative controls passed.")


if __name__ == "__main__":
    main()
