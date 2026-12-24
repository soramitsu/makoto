"""Replay the scalar package projection from Ofuda, Core and named evidence bytes."""
import json

import corevc_automatic as automatic
from corevc_automatic import checked, base

SHARED = ("CoreVCNativeLedger", "CoreVCNativePublished", "CoreVCNativePackaging")
PROOF = "CoreVCNativeRelease"
EXERCISE = "CoreVCNativeReleaseExercise"
PIN = "489291e3f3d6b360ce28febd42509d708ca110117eded48fa26740ed2e917c49"

AUDIT = checked.audit(
    (*automatic.SHARED, automatic.PROOF, *SHARED, PROOF),
    ("Auto.total", "Example.Verified.automatic", "Example.Verified.total",
     "Published.sound", "Published.total", "Published.ledger", "Published.file_order",
     "Example.Verified.release_ok", "Example.Verified.release_correct"),
    imports=("CoreVCNativePackaging",))


def instance(bundle, table):
    ns, _, count = checked.MODES[table]
    folder = bundle / "s1" / table / "locked/target/release"
    raw = (folder / "arith.ofuda").read_bytes()
    manifest = json.loads(raw)
    evidence = folder / "arith.evidence"
    paths = {path.name: path.read_bytes() for path in evidence.iterdir()}
    rows = manifest["obligations"]
    ids = {base.identity.file_key(row["evidence"]): i for i, row in enumerate(rows)}
    if len(ids) != count or len(rows) != count or ids.keys() != paths.keys():
        raise ValueError("unexpected evidence directory")
    # The checked packet has exact literal copies of these receipt bytes.
    # Match again to ensure we reference precisely the file behind each key.
    payloads = checked.inputs(bundle, table)[-1]
    quote = checked.flow_terms.quote
    bindings = []
    keys = []
    for key, i in ids.items():
        row = rows[i]
        if checked.receipt(paths[key], row["goal"]) != payloads[i]:
            raise ValueError("different receipt")
        bindings.append(f'⟨{quote(row["id"])},{quote(row["class"])},proof{i}.digest,{quote(key)}⟩')
    for key in sorted(paths):
        keys.append(f'({quote(key)},proof{ids[key]}.bytes)')
    claims = base.ARR(bindings)
    files = base.ARR(keys)
    return f"""import CoreVCNativePublished
import CoreVCNativeAutomatic

namespace {base.NS}.Example.Verified
open Bridge Verify NativeProof EvidenceReplay Windows
open Makoto.S1.CoreVC.{ns}
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def manifest : List UInt8 := {checked.chunks(raw)}
def doc : CoreJson.J := {base.production.tree(manifest)}
def header : Published.Index := ⟨{base.mixed.digest(manifest["core"])},base,{claims}⟩
def files : Published.Files := {files}
def pkg : Published.Package := ⟨octets,manifest,files⟩

theorem manifest_read : Verify.parse 256 manifest = some doc := by core_refl
theorem manifest_encoded : CoreBytes.encode 256 doc = some (packBytes manifest) := by decide +kernel
theorem header_read : Published.decode doc = some header := by core_refl
theorem assigned : Published.attach files header.rows = some packet.receipts := by core_refl
theorem exact_names : Published.Aligned files header.rows observed.goals := by decide +kernel

theorem release_ok : Published.check kernel pkg = true := by
  refine Published.check_iff.mpr ⟨doc,header,json,prog,observed.goals,packet.receipts,
    manifest_read,header_read,parsed,decoded,generated,assigned,manifest_encoded,?_,exact_names,?_⟩
  · change CoreBytes.encode 256 json = some (packBytes octets)
    rw [packed,encoded]
  · have valid := (mode_iff.mp (show chosen.accepts prog 32 observed = true from matched)).2
    simp only [formatted,Bool.and_eq_true,beq_iff_eq] at valid
    rw [Published.assemble,← valid.2]
    exact automatic

theorem release_correct : Auto.Correct prog :=
  (Published.total release_ok).2 prog
    (show CoreBytes.Projected (packBytes octets) Schema.decode prog from
      ⟨256,json,by rw [packed,encoded],decoded⟩)

#print axioms manifest_read
#print axioms manifest_encoded
#print axioms header_read
#print axioms assigned
#print axioms exact_names
#print axioms release_ok
#print axioms release_correct
end {base.NS}.Example.Verified
"""


PUBLISHED = automatic.Replay("published", "automatic", automatic.PIN, PIN, SHARED, PROOF,
                             EXERCISE, instance, AUDIT)


if __name__ == "__main__":
    automatic.main(__doc__, (automatic.AUTO, PUBLISHED))
