"""Check mutable call arguments, pre-state captures and whole-root writeback."""

import json

import flow_controls
import flow_terms


# Compare all changed row digests, then exhibit a counterexample to the
# one open obligation in each mutation, using the production binder order.
CASES = (
    ("Swap", 6, "8c0ca9c8e8fab643832a485ea51c14b6a163e28c54905fa6fbb345419d2b4644", (
        ("Overwrite", b"b = temp;", b"b = a;", [1, 2, 3],
         2, "main::swap#s3.postcondition.2", [0, 1, 0, 1, 1]),
        ("Stale", b"x == old(x)", b"x == old(y)", [4],
         4, "main::twice#s3.postcondition.1", [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1]),
        # Swapping the second call's arguments preserves both final roots
        # but changes the return value from the original y to the original x.
        ("Reverse", b"    swap(&mut x, &mut y)\n", b"    swap(&mut y, &mut x)\n", [4, 5, 6],
         6, "main::twice#s3.postcondition.3", [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0]),
    )),
    ("Mixed", 8, "3b601d49c26c9a11aecd609d65db04a06da8226ce5236f9e1b1ab86fecf46657", (
        ("Overflow", b"src < 4294967295", b"src <= 4294967295", [1, 2, 3, 5],
         1, "main::shift#s1.overflow.1", [0, 4294967295, 0, 1, 0]),
        ("Delta", b"x, 1);", b"x, 0);", [4],
         4, "main::update#s0.precondition.1", [0, 0, 0]),
        ("Writeback", b"x == old(y)", b"x == old(x)", [6],
         6, "main::update#s1.postcondition.1", [0, 1, 1, 2, 1, 1, 2]),
    )),
    # The caller precedes its callee. Input one separates the two
    # assertions on the same local, immediately before and after the call.
    ("Ahead", 4, "97560c8f77f9c10ed26beb0668c6b50c299623038ef619fe26f19b85191408a1", (
        ("Before", b"assert n == x;", b"assert n == 0;", [1, 2, 3],
         1, "main::clear#s1.assert.1", [1, 1]),
        ("After", b"assert n == 0;", b"assert n == x;", [2, 3],
         2, "main::clear#s3.assert.1", [1, 1, 0, 0]),
    )),
)
MODULES = [f"Mutable{case}" for case, *_ in CASES]
NAMES = [f"Mutable.Cases.{case}.{thm}" for case, *_ in CASES for thm in
         ("projected", "matched", "observed_valid", "accepted", "result")]
CONTROLS = [f"Mutable.Cases.{case}.{edit}.{thm}" for case, _, _, edits in CASES
            for edit, _, _, _, row, *_ in edits for thm in (f"false_row_{row}", "rejected")]


HEADER = """import MutRelease
import ExtendedSupport
namespace Makoto.S1.Mutable.Cases
open Windows NativeProof.CoreJson Bridge
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def ds : Mutable.Table := (Mutable.decode witness).getD []
def observed : Inventory := {flow_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : Mutable.decode witness = some ds := by core_refl

theorem projected : CoreBytes.Projected bytes Mutable.decode ds := ⟨64,witness,encoded,parsed⟩
theorem matched : Mutable.Matches ds observed := ⟨by core_refl,by decide +kernel⟩
"""


VALIDITY = """
theorem observed_valid : Valid observed.goals := by
  unfold observed
"""


ACCEPT = """
theorem accepted : ∀ q, CoreBytes.Projected bytes Mutable.decode q → Correct (Mutable.program q) :=
  Mutable.released projected matched observed_valid

-- Extract a concrete answer and final parameter values for every returning run.
private theorem answer (i : Nat) {p : Program State Int} {s : State} {y : Int} {frame : State → Prop}
    (ok : Correct p) (ready : (p.lookup i).pre s) (total : (p.lookup i).total = true)
    (output : ∀ t v, (p.lookup i).post s t v → v = y ∧ frame t) :
    Terminates p (p.lookup i).body s ∧
    (∃ t g, Run p (p.lookup i).body s t (.ret y) g ∧ g ∧ frame t) ∧
    ∀ t v g, Run p (p.lookup i).body s t (.ret v) g → g ∧ v = y ∧ frame t := by
  obtain ⟨term,t,v,g,run,checked,spec⟩ := ok.total _ _ ready total
  obtain ⟨rfl,done⟩ := output _ _ spec
  refine ⟨term,⟨t,g,run,checked,done⟩,?_⟩
  intro u w h exec
  obtain ⟨seen,returned⟩ := ok.safe _ _ ready _ _ _ exec
  obtain ⟨_,same,postcond⟩ := returned.resolve_left (by simp)
  cases same
  exact ⟨seen,output _ _ postcond⟩
"""


RESULT = {
    "Swap": """
theorem result {q : Mutable.Table} (read : CoreBytes.Projected bytes Mutable.decode q)
    (x y : Int) (wx : wf x) (wy : wf y) :
    let p := Mutable.program q
    let s := initial [x,y]
    let restored := fun t : State => t 0 = some x ∧ t 1 = some y
    Terminates p (p.lookup 6).body s ∧
    (∃ t g, Run p (p.lookup 6).body s t (.ret y) g ∧ g ∧ restored t) ∧
    ∀ t v g, Run p (p.lookup 6).body s t (.ret v) g → g ∧ v = y ∧ restored t := by
  cases projected.unique read
  have ready : ((Mutable.program ds).lookup 6).pre (initial [x,y]) := by
    change ∃ xs, initial [x,y] = initial xs ∧ xs.length = 2 ∧
      (∀ x ∈ xs, wf x) ∧ clauses (initial [x,y]) none []
    exact ⟨[x,y],rfl,rfl,by simp [wx,wy],by simp [clauses]⟩
  refine answer 6 (accepted ds projected) ready (by core_refl) ?_
  intro t v h
  have live : ∀ i, i < 2 → (t i).isSome = true := h.1.live
  have spec : clauses (pair (initial [x,y]) t) (some v)
      [.binary .eq (.reg 0) (.reg 1),.binary .eq (.reg 2) (.reg 3),
       .binary .eq .result (.reg 3)] := h.2.2
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (live 0 (by decide))
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (live 1 (by decide))
  simp [clauses,holds,eval,compute,pair,initial,ha,hb] at spec
  simp [ha,hb,spec.1.2,spec.2.1.2,spec.2.2.2]
""",
    "Mixed": """
theorem result {q : Mutable.Table} (read : CoreBytes.Projected bytes Mutable.decode q)
    (x y z : Int) (wx : wf x) (wy : wf y) (wz : wf z) (bound : z < 4294967295) :
    let p := Mutable.program q
    let s := initial [x,y,z]
    let updated := fun t : State => t 0 = some y ∧ t 1 = some (z + 1) ∧ t 2 = some z
    Terminates p (p.lookup 6).body s ∧
    (∃ t g, Run p (p.lookup 6).body s t (.ret y) g ∧ g ∧ updated t) ∧
    ∀ t v g, Run p (p.lookup 6).body s t (.ret v) g → g ∧ v = y ∧ updated t := by
  cases projected.unique read
  have ready : ((Mutable.program ds).lookup 6).pre (initial [x,y,z]) := by
    change ∃ xs, initial [x,y,z] = initial xs ∧ xs.length = 3 ∧ (∀ x ∈ xs, wf x) ∧
      clauses (initial [x,y,z]) none [.binary .lt (.reg 2) (.num 4294967295)]
    exact ⟨[x,y,z],rfl,rfl,by simp [wx,wy,wz],
      by simp [clauses,holds,defined,eval,compute,initial,wz,bound]⟩
  refine answer 6 (accepted ds projected) ready (by core_refl) ?_
  intro t v h
  have live : ∀ i, i < 3 → (t i).isSome = true := h.1.live
  have frozen : t 2 = some z := h.1.frozen 2 (by decide +kernel) (by decide +kernel)
  have spec : clauses (pair (initial [x,y,z]) t) (some v)
      [.binary .eq (.reg 0) (.reg 3),.binary .eq (.reg 2) (.binary .add (.reg 4) (.num 1)),
       .binary .eq .result (.reg 3)] := h.2.2
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (live 0 (by decide))
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (live 1 (by decide))
  simp [clauses,holds,eval,compute,pair,initial,ha,hb,frozen] at spec
  simp [ha,hb,frozen,spec.1.2,spec.2.1.2,spec.2.2.2]
""",
    "Ahead": """
theorem result {q : Mutable.Table} (read : CoreBytes.Projected bytes Mutable.decode q)
    (x : Int) (wx : wf x) :
    let p := Mutable.program q
    let s := initial [x]
    Terminates p (p.lookup 5).body s ∧
    (∃ t g, Run p (p.lookup 5).body s t (.ret 0) g ∧ g ∧ t 0 = some x) ∧
    ∀ t v g, Run p (p.lookup 5).body s t (.ret v) g → g ∧ v = 0 ∧ t 0 = some x := by
  cases projected.unique read
  have ready : ((Mutable.program ds).lookup 5).pre (initial [x]) := by
    change ∃ xs, initial [x] = initial xs ∧ xs.length = 1 ∧
      (∀ x ∈ xs, wf x) ∧ clauses (initial [x]) none []
    exact ⟨[x],rfl,rfl,by simpa using wx,by simp [clauses]⟩
  refine answer 5 (frame := fun t => t 0 = some x) (accepted ds projected) ready (by core_refl) ?_
  intro t v h
  have spec : clauses (pair (initial [x]) t) (some v)
      [.binary .eq .result (.num 0)] := h.2.2
  exact ⟨by simpa [eval,compute] using (spec _ List.mem_cons_self).2,
    h.1.frozen 0 (by decide +kernel) (by decide +kernel)⟩
""",
}


def rejection(case, info, row, name, values):
    text = "\nprivate abbrev bad := observed\n" + flow_controls.counterexample(info, row, name, values)
    return text + f"""
theorem rejected :
    CoreBytes.Projected bytes Mutable.decode ds ∧ Mutable.Matches ds observed ∧
    bytes ≠ {case}.bytes ∧ observed.goals ≠ {case}.observed.goals ∧ ¬ Valid observed.goals ∧
    ¬ Mutable.Matches ds {case}.observed := by
  have failed : ¬ Valid observed.goals :=
    fun ok => false_row_{row}.2.2 (ok _ (List.mem_of_getElem? false_row_{row}.1))
  have changed : observed.goals ≠ {case}.observed.goals :=
    fun same => failed (same.symm ▸ observed_valid)
  refine ⟨projected,matched,by decide +kernel,changed,failed,?_⟩
  intro wrong
  exact changed (Option.some.inj (matched.raw.symm.trans wrong.raw))
"""


def generate_suite(directory, exe, work, controls, kamotsu, *, folder, cases, results, proof=None):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, count, digest, edits in cases:
        src = (HERE / f"{folder}/{case.lower()}.mkt").read_bytes().replace(b"\r\n", b"\n")
        raw, info = observe(exe, work, src, spec, flow=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        text = HEADER + f"\nnamespace {case}\n" + evidence(raw, info)
        body = proof(case, info) if proof else "  flow_valid\n"
        text += VALIDITY + body + ACCEPT + results[case]
        if controls:
            for edit, old, new, changes, row, name, values in edits:
                if src.count(old) != 1:
                    raise ValueError(f"missing or repeated mutation site for {edit}")
                candidate = src.replace(old, new)
                altered, goals = observe(exe, work, candidate, spec, flow=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=(name,))
                text += f"\nnamespace {edit}\n" + evidence(altered, goals)
                text += rejection(case, goals, row, name, values) + f"\nend {edit}\n"
        text += f"\nend {case}\n\nend Makoto.S1.Mutable.Cases\n"
        (directory / f"Mutable{case}.lean").write_bytes(text.encode("utf-8"))


def generate(directory, exe, work, controls, kamotsu):
    generate_suite(directory, exe, work, controls, kamotsu, folder="mutable", cases=CASES, results=RESULT)
