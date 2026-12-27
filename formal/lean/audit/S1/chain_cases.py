"""Replay independent box grants with permuted slice roots through branches, loops and recursion."""

from functools import lru_cache
import json
import os
from pathlib import Path
import subprocess
import tempfile

from chain_print import Quoter
import projection_terms


OPTION_BYTE = (Path(__file__).parent / "render/templates/OptionByte.lean.in").read_text(encoding="utf-8")


def header(family, *, signed=False):
    mode = " true" if signed else ""
    dependency = "BlendActualRelease" if family == "Blend" else family + "Release"
    return f"""import {dependency}

namespace Makoto.S1.{family}.Cases
open Windows NativeProof.CoreJson Projection
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private def namesOK (vs : List Decl) :=
  let ns := vs.map Prod.fst
  decide ns.Nodup && !ns.contains "w0" && !ns.contains "b0_b"

private def title (vs : List Decl) :=
  let args := vs.map fun (n,k) => " (" ++ n ++ " : " ++ k.render ++ ")"
  "∀" ++ String.join args ++ ",\\n"

private structure Binders where
  vars : List Decl
  line : String
  ok : namesOK vars = true
  printed : line = title vars

private structure Premises where
  bs : Binders
  hyps : List (E .prop)
  lines : List String
  ok : hyps.all (fun t => t.scoped bs.vars false{mode}) = true
  printed : lines = hyps.zipIdx.map fun (t,j) =>
    "  (h" ++ toString (j+1) ++ " : " ++ t.render bs.vars false ++ ") →\\n"

private structure Evidence where
  row : Row
  lines : List String
  ok : row.checked{mode} = true
  printed : lines = row.lines

private def proveRow (id kind : String) (p : Premises) (c : E .prop) (s : String)
    (ok : c.scoped p.bs.vars false{mode} = true) (printed : s = "  " ++ c.render p.bs.vars false) :
    Evidence := by
  refine ⟨⟨id,kind,p.bs.vars,p.hyps,c⟩,p.bs.line :: p.lines ++ [s],?_,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨p.bs.ok,p.ok⟩,ok⟩
  · rw [p.bs.printed,p.printed,printed]
    rfl

private def inventory (es : List Evidence) : Inventory :=
  ⟨2,es.map Evidence.row,es.map Evidence.lines⟩

private theorem inventory_ok (es : List Evidence) (q : {family}.Shape) (h : q.goals = (inventory es).rows)
    (unique : decide ((inventory es).rows.map Row.id).Nodup = true) :
    {family}.Matches q (inventory es) := by
  refine ⟨h,?_⟩
  simp only [Inventory.checked,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨rfl,unique⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    exact a.ok
  · simp only [inventory,List.map_map]
    exact List.map_congr_left fun e _ => e.printed
"""


def evidence(raw, info, shape, quoter, family):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def program : {family}.Shape := {shape}
private def evidence : List Evidence := {quoter.rows(info)}
def observed : Inventory := inventory evidence

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : {family}.decode witness = some program := by core_refl
theorem source : CoreBytes.Projected bytes {family}.decode program := ⟨64,witness,encoded,parsed⟩
theorem matched : {family}.Matches program observed :=
  inventory_ok evidence program (by core_refl) (by decide +kernel)
"""


def accept(family, guarded=False):
    if guarded:
        return """
private theorem safe : program.Guarded := by decide +kernel
private theorem posts : program.PostsOK := by decide +kernel
theorem requires_history : ¬ program.Safe ∧ program.Apart = false := by decide +kernel

theorem valid : Valid observed.rows := Blend.guarded_checked source matched safe posts

theorem correct : ∀ t, CoreBytes.Projected bytes Blend.decode t → t.Correct :=
  Blend.released_of_valid source matched valid
"""
    if family == "Blend":
        return """
private theorem safe : program.Safe := by decide +kernel
private theorem posts : program.PostsOK := by decide +kernel

theorem valid : Valid observed.rows := Blend.checked source matched safe posts

theorem correct : ∀ t, CoreBytes.Projected bytes Blend.decode t → t.Correct :=
  Blend.released_of_valid source matched valid
"""
    proof = "(by decide +kernel)"
    if family in ("Forest", "Grid", "Nest"):
        proof = f"(({family}.Shape.interval_iff program).mpr {proof})"
    validity = (f"{family}.sufficient_release source matched" if family == "Weighted"
                else f"({family}.matches_iff source matched).mpr")
    if family == "SignedTree":
        validity = "(SignedTree.matches_finite source matched).mpr"
    return f"""
theorem valid : Valid observed.rows :=
  {validity} {proof}

theorem correct : ∀ t, CoreBytes.Projected bytes {family}.decode t → t.Correct :=
  {family}.released source matched valid
"""


def rejection(case, info, failed, values, sizes, grants, flag, *, family, roots,
              byte, byte_roots, byte_proofs, signed=False, arrays=None):
    i = [g["id"] for g in info["goals"]].index(failed)
    goal = info["goals"][i]
    names = goal["binders"]
    flags = set() if isinstance(flag, bool) else set(flag)
    if not (values.keys() | sizes.keys() | set(grants) | flags) <= set(names):
        raise ValueError(f"counterexample does not match {failed}")
    ints = [values.get(n, 0) for n in names]
    lengths = [sizes.get(n, roots.get(n.partition("_")[2], 0)) for n in names]
    if byte_roots is not None:
        fills = [byte if n.partition("_")[2] in byte_roots else 0 for n in names]
        byte = f"(({fills} : List Int)[i]?.getD 0)"
    if isinstance(flag, bool):
        flag_expr = f"fun _ => {str(flag).lower()}"
    else:
        bits = str([n in flags for n in names]).lower()
        flag_expr = f"fun i => ({bits} : List Bool)[i]?.getD false"
    opts = "[" + ", ".join("some 0" if n in grants else "none" for n in names) + "]"
    lists = f"List.replicate (({lengths} : List Nat)[i]?.getD 0) {byte}"
    for name, cells in (arrays or {}).items():
        index = names.index(name)
        if len(cells) != lengths[index] or not all(0 <= x <= 255 for x in cells):
            raise ValueError(f"bad byte array in {failed} for {name}")
        lists = f"if i = {index} then {cells} else {lists}"
        byte_proofs += f"\n      | exact sampleBytes (xs := {cells}) (by decide +kernel)"
    return f"""
private def probe : Row := {projection_terms.row(goal, signed=signed)}
private def sample : Env := {{
  ints := fun i => ({ints} : List Int)[i]?.getD 0
  lists := fun i => {lists}
  flags := {flag_expr}
  options := fun i => ({opts} : List (Option Int))[i]?.getD none }}

theorem false_row :
    observed.rows[{i}]? = some probe ∧ probe.id = "{failed}" ∧ ¬ probe.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  refine (show ¬ probe.claim.eval sample 0 from ?_) (h sample ?_)
  · simp only [probe,E.eval]
    decide +kernel
  · simp only [probe,holds_cons,holds_nil,E.eval]
    repeat' first
      | apply And.intro
      | exact True.intro
{byte_proofs}
      | exact okByte
      | exact fun _ h => False.elim (Option.noConfusion h)
      | decide +kernel
      | rfl
      | exact fun u => False.elim (Bool.false_ne_true u)
      | exact fun u => False.elim (Ne.symm Bool.false_ne_true u)
      | intro

theorem rejected :
    ¬ Valid observed.rows ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
    ¬ {family}.Matches program {case}.observed :=
  {family}.refused {case}.source {case}.valid {case}.matched source matched
    (fun h => false_row.2.2 (h _ (List.mem_of_getElem? false_row.1)))
"""


FAMILIES = ("Array", "Cross", "Multi", "Chain", "Forest", "Grid", "Nest", "Weighted",
            "Interleave", "Dispatch", "Blend", "DualMix", "SplitMix", "FrameLoop",
            "SignedTree", "WideMix", "MultiFrame", "ScatterMix", "Woven")


@lru_cache(maxsize=1)
def observed_inputs(kamotsu):
    # Both the planner and the observer consume precisely the same batch.
    env = dict(os.environ)
    if kamotsu is not None:
        env["KAMOTSU"] = str(kamotsu)
    here = Path(__file__).parent
    data = subprocess.check_output([here / "inputs/run.sh"], env=env)
    batch = json.loads(data)
    if tuple(row["family"] for row in batch) != FAMILIES:
        raise ValueError("unexpected S1 fixture order")
    plan = subprocess.check_output([here / "case_plan.sh"], input=data, env=env)
    for row in batch:
        for _, pair, _, _, edits in row["cases"]:
            pair[0] = pair[0].encode()
            for edit in edits:
                edit[1] = edit[1].encode()
    return dict(zip(FAMILIES, batch, strict=True)), dict(zip(FAMILIES, json.loads(plan), strict=True))


def families(kamotsu):
    return observed_inputs(kamotsu)[0]


def plans(kamotsu=None):
    return observed_inputs(kamotsu)[1]


@lru_cache(maxsize=1)
def decoder(kamotsu):
    directory = tempfile.TemporaryDirectory(prefix="s1-decoder-")
    build = Path(__file__).parent / "inputs/controls/build.sh"
    subprocess.run([build, directory.name, kamotsu or os.environ.get("KAMOTSU", "kamotsu")],
                   check=True)
    return directory


def decode_controls(kamotsu, family, case, raw):
    from production import tree

    package = decoder(kamotsu)
    driver = Path(package.name) / "target/debug/s1_controls"
    rules = Path(__file__).parent / "inputs/controls/rules" / (family + case + ".json")
    # Use the bytes whose identity was checked, even if the observer reuses its workspace.
    with tempfile.TemporaryDirectory(prefix="s1-observation-") as folder:
        core = Path(folder) / "core.json"
        core.write_bytes(raw)
        changes = json.loads(subprocess.check_output([driver, core, rules]))
    declarations = "".join(f"\nprivate def {name} : J := {tree(value)}" for name, value in changes)
    return declarations + rules.with_suffix(".lean.in").read_text(encoding="utf-8")


def generate_family(name, directory, exe, work, controls, kamotsu):
    inputs = families(kamotsu)[name]
    options = {key: inputs[key] for key in ("byte", "byte_roots", "guarded") if key in inputs}
    if "arrays" in inputs:
        options["arrays"] = {(case, edit): cells for case, edit, cells in inputs["arrays"]}
    if "controls" in inputs:
        options["decoded"] = {case for case, kind in inputs["controls"] if kind == "decode_controls"}
    if name in ("Blend", "DualMix", "SplitMix", "SignedTree", "Woven"):
        options["signed"] = True
    generate_cases(directory, exe, work, controls, kamotsu, name, inputs["cases"],
                   plans(kamotsu)[name]["roots"], **options)


def generate(directory, exe, work, controls, kamotsu):
    generate_family("Chain", directory, exe, work, controls, kamotsu)


def probes(failed, values):
    """Each open goal needs its own counterexample, even for one source edit."""
    if isinstance(failed, str):
        return [("", failed, values)]
    if not failed:
        raise ValueError("expected an open obligation")
    return [(f"Probe{i}", goal, ints)
            for i, (goal, ints) in enumerate(zip(failed, values, strict=True), 1)]


def generate_cases(directory, exe, work, controls, kamotsu, family, cases, roots, *,
                   byte=0, byte_roots=None, signed=False, guarded=(), arrays=None, decoded=()):
    from production import HERE, compare_rows, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    lengths = set(roots.values())
    for *_, edits in cases:
        for *_, sizes, _grants, _flags in edits:
            lengths.update(sizes.values())
    lemma = "probeBytes" if byte else "zero_bytes"
    byte_proofs = "\n".join(f"      | exact {lemma} {n}" for n in sorted(lengths))
    if byte_roots is not None:
        if not set(byte_roots) <= roots.keys():
            raise ValueError("unknown root for probe byte")
        byte_proofs += "".join(f"\n      | exact zero_bytes {n}" for n in sorted(lengths))
    for case, (src, shape), count, digest, edits in cases:
        raw, info = observe(exe, work, src, spec, aggregate=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec), alloc=True)
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        quoter = Quoter(signed=signed)
        text = evidence(raw, info, shape, quoter, family) + accept(family, case in guarded)
        if controls:
            text += OPTION_BYTE
            if case in decoded:
                text += decode_controls(kamotsu, family, case, raw)
            if arrays and any(key[0] == case for key in arrays):
                text += """
private theorem sampleBytes {xs : List Int}
    (h : xs.all (fun x => decide (0 ≤ x ∧ x ≤ 255)) = true) : BytesOK xs := by
  intro j l hi
  have inside : j.toNat < xs.length := by omega
  have ok := List.all_eq_true.mp h _ (List.getElem_mem inside)
  simpa [Makoto.Seq.get,l,List.getD_eq_getElem?_getD,inside,Word] using ok
"""
            if byte:
                text += f"""
private theorem probeBytes (n : Nat) : BytesOK (List.replicate n {byte}) := by
  intro j l h
  simp [Makoto.Seq.get,l,List.getD_eq_getElem?_getD,List.getElem?_replicate,Word]
  split <;> simp
"""
            for edit, candidate, changed, changes, failed, values, *sample in edits:
                altered, goals = observe(exe, work, candidate, spec, aggregate=True, flow_count=count)
                compare_rows(work, kamotsu, info, goals, changes)
                examples = probes(failed, values)
                if kamotsu is not None:
                    ids = tuple(goal for _, goal, _ in examples)
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec),
                                   open_ids=ids, alloc=True)
                text += f"\nnamespace {edit}\n" + evidence(altered, goals, changed, quoter, family)
                for scope, goal, ints in examples:
                    proof = rejection(case, goals, goal, ints, *sample, family=family, roots=roots,
                                      byte=byte, byte_roots=byte_roots, byte_proofs=byte_proofs,
                                      signed=signed, arrays=(arrays or {}).get((case, edit)))
                    text += f"\nnamespace {scope}\n{proof}\nend {scope}\n" if scope else proof
                text += f"\nend {edit}\n"
        text = (header(family, signed=signed) + f"\nnamespace {case}\n"
                + quoter.declarations() + "\n" + text)
        text += f"\nend {case}\n\nend Makoto.S1.{family}.Cases\n"
        (directory / f"Observed{family}{case}.lean").write_bytes(text.encode("utf-8"))
