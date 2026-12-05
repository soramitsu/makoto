"""Prove progress of the release header writer on padded and unpadded output slices."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_expr import boolean, typename
from flow import linkage, words
from frame_kernel import verify
from header_write import Header, bind
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report


class TraceHeader(Header):
    def __init__(self, image, callee, imports, padded):
        super().__init__(image, callee, imports, padded)
        self.visits = []
        self.predicates = []
        self.word_sites = []

    def summarize_block(self, symbol, pc, code):
        self.visits.append(self.image.address(symbol) + 4*pc)
        return super().summarize_block(symbol, pc, code)

    def branch(self, condition):
        self.predicates.append((self.visits[-1], condition))
        return super().branch(condition)

    def call(self, target):
        if target == self.callee:
            self.word_sites.append(self.visits[-1])
        super().call(target)


def definitions(state):
    terms = state.terms
    domain = boolean(True)
    for item in state.domain:
        domain = terms.both(domain, item.term)
    args = " ".join(terms.vars)
    lets = "".join(f"  let {v.name} : {typename(v.width)} := {expr}\n" for v, expr in terms.lines)
    actual = ",".join(f"({pc},{guard.term.name})" for pc, guard in state.predicates)
    expected = ",".join(f"({pc},{str(bool(guard.sample)).lower()})" for pc, guard in state.predicates)
    return args, terms.binders(), [
        f"def valid {terms.binders()} : Bool :=\n{lets}  {domain.name}",
        f"def evaluated {terms.binders()} : List (Nat × Bool) :=\n{lets}  [{actual}]",
        f"def fixed : List (Nat × Bool) := [{expected}]",
        f"theorem guards {terms.binders()} (admitted : valid {args} = true) : evaluated {args} = fixed := by",
        "  unfold evaluated fixed valid at *",
        "  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at *",
        "  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})",
    ]


def run(image, core, out, control):
    out, control = out.resolve(), control.resolve()
    out.mkdir(parents=True, exist_ok=True)
    symbol, callee = bind(image, core)
    start, code = image.symbol(symbol)
    ranks = get_report(control, "bounds.json", sha(image.data))["transitive"]
    require(sha((control/"Transitive.lean").read_bytes()) == ranks["source_sha256"], "transitive proof changed")
    word_bound = ranks["entry_bounds"]["frame::write_word"]
    imports, _ = linkage(image)
    bzero, = [p for p, name in imports.items() if name == "_bzero"]
    lines = ["import Transitive", "import Lean", "namespace HeaderProgress", "set_option maxRecDepth 65536",
             "set_option maxHeartbeats 0", f"def start := {start}", f"def raw : Array Nat := #{words(code)}",
             f"def wordEntry := {callee}", f"def wordBound := {word_bound}",
             f"def headerEnv : Norito.Native.Flow.Env := ⟨#[{callee}],#[{bzero}],#[],#[]⟩",
             (HERE/"header_progress.lean.inc").read_text(),
             "def WordReturns := ∀ picks, Norito.Release.Bounds.runs",
             "  (Norito.Release.Bounds.program env false imageTable) picks wordBound [wordEntry] = true",
             "theorem calleeReturns : WordReturns := entryFinishes wordEntry wordBound (by decide +kernel)"]
    costs = {}
    sources = {}
    guard_paths = []
    for padded, label in ((False, "Plain"), (True, "Padded")):
        state = TraceHeader(image, callee, imports, padded)
        state.claim(symbol)
        args, binders, decls = definitions(state)
        guard_module = "HeaderGuards" + label
        folder = out / label
        guard_source = "\n".join([f"namespace {guard_module}", *decls, f"end {guard_module}"]) + "\n"
        verify(folder, guard_module, guard_module+".guards", guard_source, namespace_audit=True)
        sources[label] = {f:sha((folder/f).read_bytes()) for f in
                          (guard_module+".lean", "problem.cnf", "refutation.lrat")}
        guard_paths.append(folder)
        lines.insert(0, "import " + guard_module)
        fuel = len(state.visits)
        require(len(state.word_sites) == 1, "wrong word writer call count")
        cost = fuel + word_bound
        costs[label] = {"caller_instructions":fuel, "including_word_writer":cost}
        lines += [f"namespace {label}", f"open {guard_module}",
                  f"theorem fixedTrace : trace raw {fuel} start fixed = some ({cost},{state.word_sites}) := by decide +kernel",
                  f"theorem entryReturns {binders} (ok : valid {args} = true) :",
                  f"    trace raw {fuel} HeaderProgress.start (evaluated {args}) = some ({cost},{state.word_sites}) ∧ WordReturns := by",
                  f"  rw [guards {args} ok]", "  exact ⟨fixedTrace, calleeReturns⟩",
                  f"end {label}"]
    lines += ["theorem stuckEntry : trace (raw.set! 0 0x14000000) 3 start [] = none := by decide +kernel",
              "end HeaderProgress", "#print axioms HeaderProgress.Padded.entryReturns"]
    module = "\n".join(lines) + "\n"
    proof = compile_module(out, "HeaderProgress", module, [out, control, *guard_paths])
    report = {"image_sha256":sha(image.data), "entries":{"frame::write_header":{"pc":start,
              "instruction_bound_including_ret":max(c["including_word_writer"] for c in costs.values()),
              "paths":costs}}, "proof_sha256":proof, "guard_proofs":sources,
              "domain":"valid disjoint output and 16-byte schema, 40 <= start <= capacity, legal Layout and payload <= 64 MiB, valid private stack and returning Darwin bzero"}
    write_json(out/"header-progress.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image", "core", "out", "control"):
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    print(run(Image(a.image), json.loads(a.core.read_bytes()), a.out, a.control)["entries"])
