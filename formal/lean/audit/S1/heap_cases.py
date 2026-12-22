"""Compare all rules-2 heap clauses in the checked Core of a single package."""
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ["HeapRecords", "HeapEval", "HeapProof", "HeapBridge", "HeapControls"]
NAMES = ["Heap.Contracts." + name for name in """
coverage prefix_eq exit_eq available requires_iff typed ensures_iff obligation_iff
control step linked source Fixture.accepted Fixture.complete Fixture.execution
Controls.full Controls.wrap Controls.refusal Controls.fresh_read Controls.gap Controls.payload
""".split()]
DIGEST = "sha256:2baf3f6663af905dd50446c3972f99995bc3f354924e72e747d9c91a822b1258"
CALLERS = {
    "vecNew": 5, "vecTryReserve": 6, "vecPush": 7, "vecRemove": 8,
    "vecExtendFromSlice": 9, "vecCapacity": 10, "sliceSwap": 11,
    "boxTryNew": 12, "sharedTryNew": 13, "sharedClone": 14, "memReplace": 15,
}
PRES = [f"main::{name}#s0.precondition.{n}" for name, n in
        (("push", 1), ("remove", 1), ("extend", 1), ("swap", 1), ("swap", 2))]


def emit(raw):
    from production import tree

    sites = ", ".join(f"observed program {idx}" for idx in CALLERS.values())
    expected = ",\n      ".join(f'expected (.Int .U8) "u8" .{name[0].upper() + name[1:]}'
                                 for name in CALLERS)
    routes = "\n".join(f'  case {name} => exact ⟨{idx}, Option.some.inj '
                       f'(congrArg (fun l => l[{n}]?) checked)⟩'
                       for n, (name, idx) in enumerate(CALLERS.items()))
    return f"""import HeapBridge
import HeapControls

namespace Makoto.S1.Heap.Contracts.Fixture
open NativeProof.CoreJson Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private def witness : J := {tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})

private theorem encoded : CoreBytes.encode 64 witness = some raw := by decide +kernel
private def program : Schema.Program :=
  (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
private theorem projected : CoreBytes.Projected raw Schema.decode program :=
  ⟨64, witness, encoded, by core_refl⟩

theorem accepted : ∃ p, CoreBytes.Projected raw Schema.decode p := ⟨program,projected⟩

private theorem checked : [{sites}] =
    [{expected}] := by core_refl

theorem complete : Linked program (.Int .U8) "u8" := by
  intro α op yes
  cases op <;> first | contradiction | skip
{routes}

theorem execution {{α : Type}} (op : Call α) (yes : declared op = true)
    (o : Oracle) (k : Nat) :
    ∀ q, CoreBytes.Projected raw Schema.decode q →
      ∃ i g f, direct q i = some (g,f) ∧ record (.Int .U8) "u8" (tag op) = some f ∧
        (Requires g op ↔ Pre op) ∧
        (Requires g op → ∃ r n, run o k op = some (r,n) ∧ n = k + draws op ∧
          Ensures f op r ∧ Post op r) :=
  source projected complete yes o k

end Makoto.S1.Heap.Contracts.Fixture
"""


# The inventory includes binder identities, unprinted terms, clauses, statement
# text and goal digests. Check it before copying any syntax into a Lean module.
INVENTORY = {
    True: "c87c60b6b04ef5eac7813093b6c7bcfca11c088afa4d2a3c91b3a7c91be4207b",
    False: "d659445e2c88171ddcf37ba9e1583a71d0756e34051c1a66383a6b10e2dc426e",
}
GUARDS = ["v@.len() < capacity(v)", "i < v.len()", "v@.len() + s@.len() <= capacity(v)",
          "i < s.len()", "j < s.len()"]
ROWS = ["push", "remove", "extend", "swapLeft", "swapRight"]
NAMES += ["Heap.Contracts.Claims." + name for name in ROWS]
CONTROLS = ["Heap.Contracts.Open." + name for name in ROWS]
MISSING = {
    "mem_swap": "fn exchange(a: &mut u8, b: &mut u8) { mem_swap(&mut a, &mut b); }",
    "vec_insert": "fn insert(v: &mut Vec<u8>, i: usize, x: u8) { vec_insert(&mut v, i, x); }",
    "vec_pop": "fn pop(v: &mut Vec<u8>) -> Option<u8> { vec_pop(&mut v) }",
    "vec_reverse": "fn reverse(v: &mut [u8]) { vec_reverse(&mut v); }",
    "vec_swap_remove": "fn swap_remove(v: &mut Vec<u8>, i: usize) -> u8 { vec_swap_remove(&mut v, i) }",
    "vec_truncate": "fn truncate(v: &mut Vec<u8>, n: usize) { vec_truncate(&mut v, n); }",
}


def missing(exe, work, src):
    extra = "\n".join(MISSING.values()) + "\n"
    (work / "main.mkt").write_bytes(src + extra.encode())
    (work / "main.spec.mkt").write_bytes(b"")
    lines = subprocess.check_output([exe, work, work, "--heap-missing"], text=True).splitlines()
    for (name, body), line in zip(MISSING.items(), lines, strict=True):
        caller = body.split("(")[0].split()[1]
        code, message, notes = json.loads(line)
        if (code != "U0007" or message != f"intrinsic record `@builtin::{name}<u8>` "
                "has no contract from `std::intrinsics`" or not notes
                or notes[0] != f"first called by `main::{caller}`"):
            raise ValueError(f"unexpected diagnostic for {name}: {line}")
    print("All six undeclared heap operations refused with U0007 at the expected callers", flush=True)


def goals(info, guarded):
    from hashlib import sha256
    from production import canonical

    if (sha256(canonical(info)).hexdigest() != INVENTORY[guarded]
            or [row["id"] for row in info["goals"]] != PRES):
        raise ValueError("changed heap goal inventory, inspect the terms before elaborating")
    ns = "Claims" if guarded else "Open"
    out = [f"namespace Makoto.S1.Heap.Contracts.{ns}"]
    for row, name in zip(info["goals"], ROWS, strict=True):
        text = row["statement"]
        if guarded:
            out.append(f"theorem {name} : {text} := by intros; assumption")
        else:
            # No capacity or elements. Extension attempts to add a single
            # zero. Both empty-slice bounds are false independently.
            witness = {"push": "⟨[],0⟩ 0", "remove": "⟨[],0⟩ 0", "extend": "⟨[],0⟩ [0]"}.get(name, "[] 0 0")
            more = "" if name.startswith("swap") else ", Makoto.V2.cap"
            out.append(f"""theorem {name} : ¬ ({text}) := by
  intro h
  specialize h {witness}
  simp [Makoto.Seq.len, Makoto.Seq.get{more}] at h""")
            if name == "extend":
                out.append("""  obtain ⟨i,lo,hi,wrong⟩ := h
  have eq : i = 0 := by omega
  simp [eq] at wrong""")
    out.append(f"end Makoto.S1.Heap.Contracts.{ns}")
    return "\n".join(out) + "\n"


def generate(directory: Path, exe: Path, work: Path, controls: bool, kamotsu):
    from production import observe, verify_release

    source = (HERE / "heap/main.mkt").read_bytes()
    raw, info = observe(exe, work, source, b"", aggregate=True, flow_count=5)
    if info["core"] != DIGEST:
        raise ValueError(f"changed heap wrapper Core: {info['core']}")
    print(f"Heap wrappers: {len(raw)} Core bytes, {info['core']}", flush=True)
    text = "import Makoto.V2\n" + emit(raw) + goals(info, True)
    if kamotsu is not None:
        verify_release(kamotsu, raw, info, sources=(source, b""), alloc=True)
    if controls:
        missing(exe, work, source)
        for guard in GUARDS:
            clause = f" requires {guard}".encode()
            if source.count(clause) != 1:
                raise ValueError(f"changed guard {guard}")
            source = source.replace(clause, b"")
        altered, info = observe(exe, work, source, b"", aggregate=True, flow_count=5)
        text += goals(info, False)
        if kamotsu is not None:
            verify_release(kamotsu, altered, info, sources=(source, b""), alloc=True, open_ids=PRES)
    (directory / "HeapCalls.lean").write_text(text, encoding="utf-8")


def standalone(directory, release, kamotsu):
    from production import observer

    with tempfile.TemporaryDirectory(prefix="heap-core-") as tmp:
        work = Path(tmp)
        exe = observer(work, HERE / "production.rs", release, extra_crates=["makoto_core", "serde_json"])
        generate(directory, exe, work, True, kamotsu)
