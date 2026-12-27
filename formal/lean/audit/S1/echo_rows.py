"""Certify selected Echo bodies from their generated rows and released statements."""

import argparse
import re
import textwrap
from pathlib import Path

import data_subset
import echo_model
import real_goals as real
import released_claims as released
import windows_values as values

HERE = Path(__file__).resolve().parent

# The slot and count are checked independently by the row probes.
TABLES = {
    "": ("echo::parse_port", 17, 40),
    "Shift": ("main::shift", 6, 27),
    "Frame": ("lines::frame", 20, 33),
}
CARRIERS = {
    "(.Slice (.Int .U8))": ("List Int", "imageList", "fitList"),
    "(.Option (.Int .U16))": ("Option Int", "imageOption", "fitOption"),
    ".Bool": ("Bool", "Image.bool", "fitBool"),
    ".MathInt": ("Int", "Image.int", "fitMath"),
    **{f"(.Int .{t})": ("Int", "Image.int", "fitInt") for t in ("U8", "U16", "U32", "U64", "Usize")},
}
PROLOGUE = """namespace Makoto.S1.Raw.Full.Goal.EchoRows{suffix}
open Schema MakotoPkg.m_echo
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
"""
END = "end Makoto.S1.Raw.Full.Goal.EchoRows{suffix}"
SIMPLIFY = """Term.holdsEq,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.holdsGt,
      Term.holdsNot,Term.holdsOr,Term.holdsImp,Term.holdsApp,Term.valApp,Term.valVar,
      Term.valInt,Term.valLen,Term.valGet,Term.valSet,imageSet,listEq,Term.valBin,Term.valTest,Term.valCons,Term.valNil,
      Term.valNode,holdsAllInt,holdsAllMath,withFree,withBound,judgedEq,Image.numInt,
      Image.childrenNode,intEq,boolEq,optionEq,optionSome,optionNone,len,get,numeric,Term.holdsNe,ne_eq"""


def candidates(lines, count=40):
    bindings, hyps, result = {}, [], []
    for line in lines:
        tag, value = line.split(" ", 1)
        if tag == "v":
            n, ty = value.split(" ", 1)
            real.require(ty in CARRIERS and n.isdecimal() and n not in bindings, "bad binder")
            bindings[n] = ty
        elif tag in ("h", "c"):
            real.require(re.fullmatch(r"[(.a-zA-Z0-9 )]+", value), "unexpected syntax")
            if tag == "c":
                result.append((bindings, hyps, value))
                bindings, hyps = {}, []
            else:
                hyps.append(value)
        else:
            raise ValueError("unrecognized row")
    real.require(not bindings and not hyps and len(result) == count, "incomplete syntax")
    return result


def interpretation(k, term, statement, bindings):
    indices = list(dict.fromkeys(re.findall(r"\(\.free (\d+) ", term)))
    args = ["(p : Program)", "(ρ : Valuation)"]
    uses = ["p", "ρ"]
    eqs = []
    for n in indices:
        name, image, _ = CARRIERS[bindings[n]]
        args.append(f"{{v{n} : {name}}} (e{n} : ρ (.free {n} {bindings[n]}) = {image} v{n})")
        eqs.append(f"e{n}")
        uses.append(f"e{n}")
    proof = []
    # Neither released specification can be used until h1 has established
    # the byte domain. The direct proof of h1 below uses no specification.
    if ".app " in term:
        args += ["[m : Meaning]", "(model : EchoModel.Exact m)", "(bounds : EchoParse.Bytes v0)"]
        uses += ["model", "bounds"]
        if term.startswith("(.pick "):
            statement = f"WindowsValues.returned v0 v{indices[0]}"
            proof = [f"  exact resultClause (p := p) e0 e{indices[0]} bounds model"]
        else:
            proof = [
                "  have dec : ∀ i : Int, Meaning.value 0 [imageList v0,.int i] =",
                "      .int (sf_decimal v0 i) := (model v0 bounds).1",
                "  have port : Meaning.truth 1 [imageList v0] ↔ sf_valid_port v0 := (model v0 bounds).2",
            ]
            eqs += ["dec", "port"]
    else:
        args.append("[Meaning]")
    if not term.startswith("(.pick "):
        proof.append(f"  simp only [form{k},{','.join(eqs)},{SIMPLIFY}]")
    return "\n".join(
        [
            f"def form{k} : Term := {term}",
            f"theorem meaning{k} {' '.join(args)} :",
            f"    form{k}.holds p ρ ↔ ({statement}) := by",
            *proof,
        ]
    ), f"(meaning{k} {' '.join(uses)})"


def tables(syntax, statements, suffix=""):
    """Use the released binder order to name values, never to guess a Core slot.

    Each distinct pair of candidate term and renamed proposition gets an
    equivalence proof. The checked table is compared with the actual Lean
    syntax before any row proof can be applied to an obligation.
    """
    facts = ["import EchoRowFacts", PROLOGUE.format(suffix=suffix)]
    known, rows = {}, []
    for index, ((bindings, hyps, claim), original) in enumerate(zip(syntax, statements, strict=True)):
        lines = original["raw"].splitlines()
        params = re.findall(r"\((\w+) : ([^)]+)\)", lines[0])
        names = {}
        for n, (name, ty) in zip(bindings, params, strict=True):
            real.require(name not in names and ty == CARRIERS[bindings[n]][0], "binder type mismatch")
            names[name] = f"v{n}"
        declarations, matches = [], []
        for j, (code, line) in enumerate(zip([*hyps, claim], lines[1:], strict=True), 1):
            if j <= len(hyps):
                head = f"  (h{j} : "
                real.require(line.startswith(head) and line.endswith(") →"), "binder syntax")
                line = line[len(head) : -3]
            statement = re.sub(r"\b\w+\b", lambda m, names=names: names.get(m[0], m[0]), line.strip())
            key = code, statement
            if key not in known:
                k = len(known)
                lemma, use = interpretation(k, code, statement, bindings)
                known[key] = (k, use)
                facts.append(lemma)
            k, use = known[key]
            declarations.append(f"form{k}")
            matches.append(use)
        rows.append(row_proof(index, bindings, declarations, matches, suffix))
    facts.append(END.format(suffix=suffix))
    return "\n\n".join(facts), rows


def row_proof(index, bindings, terms, matches, suffix):
    pairs = ",".join(f"({n},{t})" for n, t in bindings.items())
    args = " ".join(f"v{n}" for n in bindings)
    premise = " ".join(f"x{n}" for n in bindings)
    hyps = " ".join(f"h{i + 1}" for i in range(len(matches) - 1))
    lines = [
        f"def row{index} : Row := ⟨[{pairs}],[{','.join(terms[:-1])}],{terms[-1]}⟩",
        f"theorem proven{index} : Proven row{index} := by",
        f"  intro p m model ρ {premise} {hyps}",
    ]
    for n, ty in bindings.items():
        lines.append(f"  obtain ⟨v{n},e{n}⟩ := {CARRIERS[ty][2]} x{n}")
    lines.append(f"  have first := {matches[0]}.mp h1")
    if any("bounds" in use for use in matches):
        lines.append("  have bounds : EchoParse.Bytes v0 := first.2.2")
    lines.append(f"  apply {matches[-1]}.mpr")
    # In the four return clauses the original dependent match mentions
    # the last two hypotheses. Split on the result to reduce both matches.
    returns = [n for n, ty in bindings.items() if ty.startswith("(.Option")]
    step = "have answer :=" if returns else "exact"
    lines.append(f"  {step} WindowsValues{suffix}.claim{index} {args} first")
    lines.extend(f"    ({use}.mp h{i})" for i, use in enumerate(matches[1:-1], 2))
    if returns:
        (result,) = returns
        lines.append(f"  cases v{result} <;> exact answer")
    return "\n".join(lines)


def direct(rows, suffix=""):
    claims = [
        "import EchoValues",
        "open MakotoPkg.m_echo",
        f"namespace Makoto.S1.WindowsValues{suffix}",
        "set_option autoImplicit false",
        "set_option linter.unusedVariables false",
        "set_option maxHeartbeats 2000000",
        "set_option linter.unusedSimpArgs false",
    ]
    for i, g in enumerate(rows):
        body = textwrap.indent(values.proof("echo", g), "  ")
        claims.append(f"theorem claim{i} :\n{g['raw']} := by\n{body}")
    claims.append(f"end Makoto.S1.WindowsValues{suffix}")
    return "\n".join(claims) + "\n"


def modules(syntax, rows, item=""):
    prefix, suffix = ("Echo" + item, "." + item) if item else ("EchoRow", "")
    slot = TABLES[item][1]
    meanings, proofs = tables(syntax, rows, suffix)
    result = {prefix + "Meanings": meanings + "\n"}
    prologue, end = PROLOGUE.format(suffix=suffix), END.format(suffix=suffix)
    imports = []
    for index in range(0, len(proofs), 5):
        name = f"{prefix}Rows{index}" if item else f"EchoRows{index}"
        head = f"import {prefix}Meanings\nimport {prefix}Claims\nimport EchoRowBridge\n"
        result[name] = head + prologue + "\n\n".join(proofs[index : index + 5]) + "\n" + end + "\n"
        imports.append("import " + name)
    table = ",".join(f"row{i}" for i in range(len(rows)))
    verified = ",".join(f"proven{i}" for i in range(len(rows)))
    if item:
        imports.append("import EchoSelectedRows")
        conclusion = f"""theorem certified {{bs : List UInt8}} (ok : verifySelected allRows bs {slot} = true) :
    Executable bs {slot} allRows := executable complete ok"""
    else:
        conclusion = """theorem certified {bs : List UInt8} {i : Nat} (ok : verify allRows bs i = true) :
    Correct bs i := total complete ok"""
    result[prefix + "Checked" if item else "EchoRowsChecked"] = (
        "\n".join(imports)
        + "\n"
        + prologue
        + f"""
def allRows : List Row := [{table}]

theorem complete : ∀ r ∈ allRows, Proven r := by
  simp only [allRows,List.forall_mem_cons]
  exact ⟨{verified},fun _ h => False.elim (List.not_mem_nil h)⟩

{conclusion}

#print axioms certified
{end}
"""
    )
    return result


def check(args):
    packet = argparse.Namespace(work=args.claims.resolve(), reviewed=args.reviewed.resolve())
    data = released.packet(packet, "echo")
    all_rows = released.bind("echo", data, released.package.sources()["Makoto.Prelude"])
    real.require(len(all_rows) == 233, "Echo inventory")
    tree = args.work.resolve()
    base = (*echo_model.MODULES, *data_subset.MODULES, "EchoRowFacts", "EchoRowBridge", "EchoSelectedRows")
    first = {n: (HERE / (n + ".lean")).read_text(encoding="utf-8") for n in dict.fromkeys(base)}
    imports = ["EchoSelectedRows", "DataSubsetCert"]
    selected = {}
    for item, (name, _, count) in TABLES.items():
        selected[item] = [r for r in all_rows if r["item"] == name]
        real.require(len(selected[item]) == count, f"{name} inventory")
        module = "Echo" + (item or "Row") + "Claims"
        first[module] = direct(selected[item], "." + item if item else "")
        imports.append(module)
    root = echo_model.GOAL + "EchoRows."
    released.replay(
        tree, args.checked, first, [root + "total", root + "executable"], imports, data[2]["definitions"]
    )
    core = tree / "echo.json"
    core.write_bytes(data[0])
    generated, targets, roots = {}, [], []
    for item, (_, slot, count) in TABLES.items():
        lines = released.machine.execute(tree, ["--run", HERE / "EchoRowSyntax.lean", core, str(slot)])
        generated.update(modules(candidates(lines, count), selected[item], item))
        scope = root + (item + "." if item else "")
        targets.extend([scope + "certified", scope + "complete"])
        roots.append("Echo" + (item or "Rows") + "Checked")
    for name in (
        "EchoPortLiteral", "EchoPortAssertions", "EchoPair", "EchoSelection",
        "EchoShiftInput", "EchoShiftTyped", "EchoFrameInput", "EchoFramePost",
        "EchoFrameTyped", "EchoTestEntries", "EchoTyped",
    ):
        generated[name] = (HERE / (name + ".lean")).read_text(encoding="utf-8")
    targets.extend(echo_model.GOAL + "EchoPortLiteral." + key for key in ("forced", "valid", "sound", "certified"))
    targets.extend(echo_model.GOAL + "EchoPair." + key for key in ("transfer", "afterFirst", "afterSecond", "valid"))
    targets.extend(echo_model.GOAL + "EchoSelection." + key for key in ("sound", "certified"))
    for module, keys in (
        ("EchoShiftInput", ("ready", "preserved", "shifted", "withSlices", "total")),
        ("EchoFrameInput", ("ready", "promises_iff", "exactResult", "total", "executes")),
        ("EchoTestEntries", ("nullary", "rejects", "unitResult", "entry", "certified")),
        ("EchoTyped", ("parses", "frames", "shifts", "certified")),
    ):
        targets.extend(f"{echo_model.GOAL}{module}.{key}" for key in keys)
    roots.append("EchoTyped")
    released.machine.replay(tree, generated, 2)
    audit = released.machine.scalar.verified.theorem_audit(list(generated), targets, roots)
    print(*released.machine.execute(tree, ["--stdin"], audit), sep="\n")
    probes = {
        "EchoTypedProbe": [
            "Echo typed entries verified, 2 complete lines, 1 unfinished tail, 7 parser cases and 7 refusals."
        ],
        "EchoTestEntriesProbe": [
            "Echo tests 11, 12 and 19 returned Unit in 6 runs and hit 9 budget limits.",
            "Rejected 54 declaration edits, 1 package edit and 6 nonempty argument lists.",
        ],
        "EchoFrameTypedProbe": [
            "Echo frame verified exact result and preserved input. Rejected 8 signature and 13 postcondition edits."
        ],
        "EchoShiftTypedProbe": [
            ("Echo shift verified typed returned bytes, length and prefix. "
             "Rejected 3 input and 11 output declaration edits.")
        ],
        "EchoSelectionProbe": [
            "Echo checked 115 questions in 6 bodies, including 9 in the two-shift caller.",
            "Rejected 27 missing premises, 9 false claims, 2 altered shifts and 1 missing callee.",
        ],
        "EchoRowProbe": ["Echo parser verified 40 semantic rows and refused 7 table edits."],
        "EchoPortAssertionsProbe": [
            "Echo port checks proved 46 rows across 3 functions and ran 2 callers and 21 parser inputs.",
            "Rejected 30 assertion and 105 comparison edits, 2 changed calls and 1 missing callee.",
        ],
        "EchoFrameProbe": [
            "Echo frame verified 33 semantic rows, 7 table edits, 1 code edit and 681 executions."
        ],
        "EchoShiftProbe": [
            "Echo shift verified 27 semantic rows, 7 table edits, 1 code edit and 56 executions."
        ],
    }
    for name, expected in probes.items():
        results = released.machine.execute(tree, ["--run", HERE / (name + ".lean"), core])
        real.require(results == expected, f"unexpected {name} controls {results!r}")
        print(*results, sep="\n")
    real.require(
        data == released.packet(packet, "echo") and core.read_bytes() == data[0], "changed Echo release inputs"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--claims", type=Path, required=True, help="output directory of windows_claims.py")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Echo archive directory")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    check(parser.parse_args())
