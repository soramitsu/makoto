"""Reconstruct the domain-checked equations of each recursive declaration in a native release."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import receipt_identity as identity

HERE = Path(__file__).resolve().parent


def atom(text, start):
    """Read one printer-emitted application argument with its original parentheses."""
    if text[start] == "(":
        depth = 0
        for pos in range(start, len(text)):
            depth += (text[pos] == "(") - (text[pos] == ")")
            if depth == 0:
                return pos + 1
    else:
        word = re.match(r"[A-Za-z_][A-Za-z_0-9.]*", text[start:])
        if word:
            return start + word.end()
    raise ValueError(f"unsupported recursive argument near {text[start:start+60]}")


@dataclass
class Declaration:
    name: str
    params: list
    result: str
    domain: str
    default: str
    body: str
    rank: str

    @property
    def tag(self):
        return self.name.replace(".", "_")

    def calls(self):
        """Include every occurrence of this qualified recursive symbol."""
        pattern = re.compile(r"\b" + re.escape("MakotoPkg." + self.name) + r"\b")
        sites = []
        for m in pattern.finditer(self.body):
            pos = m.end()
            args = []
            for _ in self.params:
                if self.body[pos:pos+1] != " ":
                    raise ValueError(f"incomplete call to {self.name}")
                end = atom(self.body, pos+1)
                args.append(self.body[pos+1:end])
                pos = end
            if sites and sites[-1][1] > m.start():
                raise ValueError(f"nested recursive operands in {self.name}")
            sites.append((m.start(), pos, args))
        if not sites:
            raise ValueError(f"missing recursive occurrence in {self.name}")
        return sites


def inventory(text):
    items = []
    for block in text.split("\n\n"):
        if "\ntermination_by" not in block:
            continue
        header, expr, measure, proof = block.splitlines()
        h = re.fullmatch(r"def (m_\w+\.sf_\w+) ((?:\(\w+ : [\w. ]+\) )+): ([\w. ]+) :=", header)
        if not h or not measure.startswith("termination_by ") or proof != "decreasing_by makoto_decreasing":
            raise ValueError(f"unsupported recursive definition: {header}")
        name, fields, kind = h.groups()
        params = re.findall(r"\((\w+) : ([\w. ]+)\)", fields)
        body = expr.strip()
        if body.startswith("if g0 : "):
            domain = body.removeprefix("if g0 : ").split(" then ", 1)[0]
            default = body.rsplit(" else ", 1)[1]
        elif body.startswith("@dite "):
            result = f"({kind})" if " " in kind else kind
            start = "@dite " + result + " "
            if not body.startswith(start):
                raise ValueError(f"wrong result carrier in {name}")
            domain = body[len(start):].split(" (Classical.propDecidable _) (fun g0 => ", 1)[0]
            default = body.rsplit(" (fun g0 => ", 1)[1].removesuffix(")")
        else:
            raise ValueError(f"unrecognized source domain in {name}")
        items.append(Declaration(name, params, kind, domain, default, body, measure.removeprefix("termination_by ")))
    if len({i.name for i in items}) != len(items) or len(items) != text.count("\ntermination_by "):
        raise ValueError("recursive declaration duplicated or omitted")
    return items


def conjunction_pattern(domain, leaf=None):
    counter = 0
    def visit(expr):
        nonlocal counter
        while expr.startswith("(") and atom(expr, 0) == len(expr):
            expr = expr[1:-1]
        level = 0
        for i, char in enumerate(expr):
            if level == 0 and char == "∧":
                return "⟨" + visit(expr[:i].strip()) + "," + visit(expr[i+1:].strip()) + "⟩"
            level += (char == "(") - (char == ")")
        counter += 1
        return leaf or ("h" + str(counter))
    return visit(domain)


def section(d):
    binders = " ".join(k for k, _ in d.params)
    fields = "\n".join(f"  {k} : {t}" for k, t in d.params)
    arguments = ",".join(k for k, _ in d.params)
    guarded = d.body
    for start, end, args in reversed(d.calls()):
        prepare = ""
        if d.name == "m_simdutf8.sf_scan":
            prepare = ("have word : 0 ≤ b4_word ∧ b4_word ≤ 18446744073709551615 := "
                       "⟨Makoto.Word.le_bor (n := 64) (s := false) (by decide), "
                       "Makoto.Word.bor_le (n := 64) (s := false) (by decide)⟩; ")
        if d.name == "m_simdutf8.sf_walk" and "b5_stop" in args:
            prepare = ("have upper : b5_stop ≤ x0_end := (by by_cases h : b5_stop ≤ x0_end; "
                       "exact h; simp [h] at c7); dsimp only [b5_stop,b4_lead] at *; ")
        if d.name == "m_literal.sf_crc":
            callee = ("by dsimp only [domain,rank]; "
                      "exact ⟨prefix_domain x0_data (fun x => 0 ≤ x ∧ x ≤ 255) g0, "
                      "Source.prefix_descent _ (by have := Makoto.Seq.len_nonneg x0_data; omega)⟩")
        else:
            term = conjunction_pattern(d.domain, "(by first | assumption | omega)")
            callee = (f"by dsimp only [domain,rank]; rcases g0 with {conjunction_pattern(d.domain)}; "
                      f"{prepare}exact ⟨{term}, by omega⟩")
        guarded = guarded[:start] + "(invoke ⟨" + ",".join(args) + f"⟩ ({callee}))" + guarded[end:]
    return f"""
namespace {d.tag}
structure Args where
{fields}
def domain : Args → Prop | ⟨{arguments}⟩ => {d.domain}
def rank : Args → Nat | ⟨{arguments}⟩ => {d.rank}
noncomputable def body : Body Args ({d.result}) domain rank
  | ⟨{arguments}⟩, invoke =>
    {guarded}
noncomputable def emitted : Args → {d.result}
  | ⟨{arguments}⟩ => MakotoPkg.{d.name} {binders}
theorem equations : Satisfies body emitted := by
  rintro ⟨{arguments}⟩
  change MakotoPkg.{d.name} {binders} = _
  rw [MakotoPkg.{d.name}.eq_1]
  rfl
theorem unique_result (other : Args → {d.result}) (consistent : Satisfies body other) :
    other = emitted := funext (unique body other emitted consistent equations)
theorem outside (a : Args) (failed : ¬domain a) : emitted a = {d.default} := by
  rcases a with ⟨{arguments}⟩
  change MakotoPkg.{d.name} {binders} = _
  rw [MakotoPkg.{d.name}.eq_1]
  dsimp only [domain] at failed
  exact dif_neg failed
end {d.tag}
"""


HEADER = '''import MakotoPkg.Defs
import audit.NativeProof.RecursiveDomains
import Makoto.Proof.Word
import Lean
open NativeProof NativeProof.RecursiveDomains
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
'''


def termination_goals(declarations, inventory):
    """Check the complete per-function call count against original ordered obligations."""
    by_name = {d.name.removeprefix("m_").replace(".sf_", "::"): d for d in declarations}
    out = {d.name: [] for d in declarations}
    for ident, statement in inventory["statements"]:
        if "#d.termination." not in ident:
            continue
        item, number = ident.split("#d.termination.")
        d = by_name[item]
        if number != str(len(out[d.name])+1):
            raise ValueError(f"unexpected termination obligation ordinal in {ident}")
        out[d.name].append((ident, statement))
    if any(len(out[d.name]) != len(d.calls()) for d in declarations):
        raise ValueError("signed recursive occurrences differ from the termination inventory")
    return out


def proof_unit(declarations, goals):
    parts = [HEADER]
    for d in declarations:
        parts.append(section(d))
        checked = [f"{d.tag}.{name}" for name in ("equations", "outside", "unique_result")]
        for i, (_, statement) in enumerate(goals[d.name], 1):
            name = f"{d.tag}.termination{i}"
            checked.append(name)
            if d.name == "m_literal.sf_crc":
                proof = """intro x0_data _ positive
  have nonnegative := Makoto.Seq.len_nonneg x0_data
  change 0 ≤ Makoto.Seq.len x0_data ∧ Makoto.Seq.len (Source.init x0_data) < Makoto.Seq.len x0_data
  rw [Source.prefix_length]
  omega"""
            else:
                proof = "intros\n  omega"
            parts.append(f"theorem {name} : {statement} := by\n  {proof}\n")
        names = ",".join("`"+name for name in checked)
        parts.append(f"""open Lean in
run_cmd
  for name in [{names}] do
    for a in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected assumption {{a}} in {{name}}"
""")
    return "\n".join(parts)


def run_module(lean_bin, env, work, name, source, library=False):
    name_path = Path(*name.split("."))
    output = work / name_path.with_suffix(".lean")
    output.parent.mkdir(exist_ok=True)
    output.write_text(source)
    opts = ["-Dlinter.unusedVariables=false"] if library else []
    result = subprocess.run([lean_bin / "lean", "-DwarningAsError=true", *opts, "-o",
                             name_path.with_suffix(".olean"), name_path.with_suffix(".lean")],
                            cwd=work, env=env, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    subprocess.run([lean_bin / "leanchecker", name], cwd=work, env=env, check=True)


def negative(lean_bin, env, work, name, old, new, source, expected):
    if source.count(old) != 1:
        raise ValueError(f"cannot locate unique mutation point for {name}")
    (work / f"{name}.lean").write_text(source.replace(old, new))
    result = subprocess.run([lean_bin / "lean", "-DwarningAsError=true", f"{name}.lean"], cwd=work, env=env,
                            text=True, capture_output=True)
    output = result.stdout + result.stderr
    if not result.returncode or expected not in output:
        raise ValueError(f"expected {name} to fail its proof with {expected!r}:\n{output}")


def controls(lean_bin, env, work, ds, goals):
    single = {d.name: d for d in ds}
    sha = proof_unit([single["m_sha2.sf_load_words"]], goals)
    negative(lean_bin, env, work, "WrongOperand",
             "invoke ⟨x0_block,(x0_n - (1 : Int))⟩", "invoke ⟨x0_block,x0_n⟩", sha, "omega could not prove")
    negative(lean_bin, env, work, "WrongDomain",
             "invoke ⟨x0_block,(x0_n - (1 : Int))⟩", "invoke ⟨[],(x0_n - (1 : Int))⟩", sha,
             "omega could not prove")
    payload = proof_unit([single["m_payload.sf_groups"]], goals)
    negative(lean_bin, env, work, "WrongReturn", "else ((1 : Int) +",
             "else ((2 : Int) +", payload, "rfl")
    negative(lean_bin, env, work, "WrongDefault", "else (0 : Int)\nnoncomputable def emitted",
             "else (1 : Int)\nnoncomputable def emitted", payload, "rfl")


def qualify(args):
    archive = args.archive.resolve(strict=True)
    ofuda = json.loads(archive.read_bytes())
    harness = (args.harness or identity.dag.lib_test_harness()).resolve(strict=True)
    lean_bin = args.lean_bin or Path(subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=identity.dag.FORMAL, text=True).strip()).parent
    with tempfile.TemporaryDirectory(prefix="makoto-recursive-domains-") as tmp:
        work = Path(tmp).resolve()
        data = work / "original.json"
        observation = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(args.package.resolve(strict=True)),
                           MAKOTO_AUDIT_TRACE=str(data))
        observation.pop("MAKOTO_AUDIT_GOAL", None)
        subprocess.run([harness, "--exact", identity.OBSERVER, "--ignored"], env=observation, check=True)
        original = json.loads(data.read_bytes())
        count = identity.check(ofuda, original, lambda k: (archive.with_suffix(".evidence") / k).read_bytes())
        ds = inventory(original["definitions"])
        if not ds:
            raise ValueError("expected recursive definitions from the signed Norito package")
        goals = termination_goals(ds, original)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(args.lean_path.resolve(strict=True)),
                                                         str(identity.dag.FORMAL / ".lake/build/lib/lean")]))
        run_module(lean_bin, env, work, "MakotoPkg.Defs", original["definitions"], library=True)
        run_module(lean_bin, env, work, "RecursiveCorpus", proof_unit(ds, goals))
        controls(lean_bin, env, work, ds, goals)
        if args.inventory:
            observations = [{"declaration": d.name, "parameters": d.params, "result": d.result, "domain": d.domain,
                             "default": d.default, "rank": d.rank, "body": d.body,
                             "calls": [{"arguments": a, "obligation": ident, "statement": s}
                                       for (_, _, a), (ident, s) in zip(d.calls(), goals[d.name], strict=True)]}
                            for d in ds]
            args.inventory.write_text(json.dumps({"base": ofuda["base"], "declarations": observations},
                                                  ensure_ascii=False, indent=2) + "\n")
        print(f"Checked all {len(ds)} recursive declarations and {sum(map(len, goals.values()))} recursive sites "
              f"against the {count}-goal release. Each site preserves its source domain and strictly decreases "
              "its rank. Checked total return equations, defaults and the released termination statements. "
              "Refused a nondecreasing call, an invalid callee domain, a changed recursive return and a changed default.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--harness", type=Path, help="kamotsu lib test executable")
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and leanchecker")
    parser.add_argument("--lean-path", type=Path, default=identity.dag.FORMAL / ".lake/build/lib/lean")
    parser.add_argument("--inventory", type=Path, help="write the verified per-site guards, operands and goals to JSON")
    qualify(parser.parse_args())


if __name__ == "__main__":
    main()
