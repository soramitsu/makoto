"""Qualify both signed payload quotient declarations directly from the canonical Core."""
import copy
from pathlib import Path

from recursive_domains import inventory, run_module
from scoped_word import MATH, SEQ, Reader, arguments, qualify_release, require

HERE = Path(__file__).resolve().parent
SIGNATURES = {"groups": ((MATH,), MATH), "var_bytes": ((SEQ, MATH, MATH), "Bool")}


def fields(fn, index, decl):
    signature, result = SIGNATURES[fn]
    reader = Reader(index, decl, signature, result)
    req, = decl["requires"]
    rank, = decl["decreases"]
    pre = reader.read(req["prop"], "Bool")
    measure = reader.read(rank, MATH)
    require(not reader.sites, "recursive call in the domain or measure")
    body = reader.read(decl["body"], result)
    operand, = reader.sites
    return {"pre": pre, "rank": measure, "body": body, "arg": operand, "id": str(index)}


def module(core, observed):
    template = HERE.joinpath("QuotientRelease.lean.in").read_text()
    definitions = {d.name: d for d in inventory(observed["definitions"])}
    statements = dict(observed["statements"])
    for name in SIGNATURES:
        (i, decl), = [(i, d) for i, d in enumerate(core["spec_fns"])
                      if d["name"] == {"module": "payload", "name": name}]
        d = definitions[f"m_payload.sf_{name}"]
        require([ty for _, ty in d.params] == (["Int"] if name == "groups" else ["List Int", "Int", "Int"]),
                f"unexpected emitted signature for {name}")
        require(d.result == ("Int" if name == "groups" else "Prop"), f"wrong return type in {name}")
        actual = fields(name, i, decl)
        actual.update(domain=d.domain, emittedrank=d.rank,
                      statement=statements[f"payload::{name}#d.termination.1"])
        for key, value in actual.items():
            template = template.replace(f"@{name}.{key}@", value)
        # Bind the printed domain and rank to the actual declaration parameters by slot.
        for j, (var, _) in enumerate(d.params):
            template = template.replace(f"@{name}.{j}@", var)
    return template


def changed(core, fn, variant):
    index, = [i for i, d in enumerate(core["spec_fns"]) if d["name"] == {"module": "payload", "name": fn}]
    decl = copy.deepcopy(core["spec_fns"][index])
    body = decl["body"]["kind"]
    if fn == "groups":
        _guard, base, recursive = body["If"]
        if variant == "base":
            base["kind"] = {"Int": "2"}
        else:
            recursive["kind"]["Binary"][2]["kind"]["Call"][1][0]["kind"]["Binary"][2]["kind"] = {"Int": "64"}
    else:
        chain, cases = body["Binary"][1:]
        if variant == "boundary":
            for _ in range(3):
                chain = chain["kind"]["Let"][2]
            comparison = chain["kind"]["Binary"][2]["kind"]["Binary"]
            require(comparison[0] == "Lt", "missing exclusive sequence boundary")
            comparison[0] = "Le"
        else:
            _small, _match, more = cases["kind"]["If"]
            args = more["kind"]["Binary"][2]["kind"]["Call"][1]
            require(args[1]["kind"]["Binary"][0] == "Add", "missing offset advance")
            args[1]["kind"]["Binary"][2]["kind"] = {"Int": "0"}
    return fields(fn, index, decl)


def controls(core):
    return f"""import QuotientRelease
open NativeProof.ScopedWordCore
open SignedQuotients
def e : Locals := fun _ => 0
def zero : Calls := fun _ _ => 0
def answerAtOne : Calls := fun _ a => if a.offset = 1 then 1 else 0

theorem wrongBase :
    eval zero ⟨[],0,0⟩ e groupBody = 1 ∧
    eval zero ⟨[],0,0⟩ e {changed(core,"groups","base")["body"]} = 2 := by
  simp [groupBody, eval]

theorem wrongDivisor :
    eval zero ⟨[],0,128⟩ e groupArg = 1 ∧
    eval zero ⟨[],0,128⟩ e {changed(core,"groups","divisor")["arg"]} = 2 := by decide

theorem wrongIndex :
    ¬ eval zero ⟨[],0,0⟩ e varBody ∧
      eval zero ⟨[],0,0⟩ e {changed(core,"var_bytes","boundary")["body"]} := by
  simp [varBody, eval, assign, Makoto.Seq.len, Makoto.Seq.get]

theorem unsafeIndex :
    safe zero (fun _ _ => True) ⟨[],0,0⟩ e varBody ∧
    ¬ safe zero (fun _ _ => True) ⟨[],0,0⟩ e {changed(core,"var_bytes","boundary")["body"]} := by
  simp [varBody, safe, eval, assign, Makoto.Seq.len]

theorem wrongAdvance :
    eval answerAtOne ⟨[128,1],0,128⟩ e varBody ∧
    ¬ eval answerAtOne ⟨[128,1],0,128⟩ e {changed(core,"var_bytes","advance")["body"]} := by
  simp [answerAtOne, varBody, eval, assign, Makoto.Seq.len, Makoto.Seq.get]
"""


def check(core, observed, count, lean_bin, env, work):
    run_module(lean_bin, env, work, "QuotientRelease", module(core, observed))
    run_module(lean_bin, env, work, "QuotientEdits", controls(core))
    print(f"{count} signed goals. Checked complete source domains, guarded returns, default results, ranks, "
          "reached operation safety and original termination for payload::groups and payload::var_bytes. "
          "Four concrete counterexamples distinguish changes to the base case, divisor, index bound and callee offset.")


if __name__ == "__main__":
    qualify_release(arguments(__doc__), check)
