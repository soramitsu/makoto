"""Reviewed text bindings between SourceAssumptions.lean and the parser and front end.

SourceAssumptions.lean proves a statement over a modeled list of items (lemmas,
Axiom items and function bodies with nested proof steps and hand-chosen
executable pieces). It has no map from the parsed Rust AST to that list. This
script binds the model to the Rust source as text. Each entry of RULES is a
snippet that must occur exactly once in the listed items, and its presence sets
one Boolean of SourceAssumptionRules.lean; all 28 snippets are in the front end,
and the parser functions contribute only to the digest. A recognized textual
weakening sets the Boolean to false, and `--mutations` checks that compiling
SourceAssumptions.lean then fails with an error located in that module (not the
failure of a named theorem). That shows the proof depends on each flag; the
weakened Rust is never compiled or run. SHAPE is the SHA-256 of the selected
labeled text of the listed items after reverting recognized weakenings; an
unexpected change to that text changes it (or stops extraction when a snippet
becomes missing or ambiguous) and requires a review of the model. Text outside
the selected slices, such as an attribute before a header, is not covered.
"""
import argparse
import hashlib
from pathlib import Path

import re

from assumption_ledger import TOKENS, item
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
CRATES = HERE.parents[3] / 'crates'
OUTPUT = HERE / 'SourceAssumptionRules.lean'

# Complete functions on the path from parsed syntax to the Core item tables,
# pinned as text. The parser entries include where the `assume` keyword is
# parsed (executable statements and proof steps; specification blocks refuse it
# but allow immutable `let`) and the index and array forms. The constant
# evaluator and specification blocks are pinned because the compiler comparison
# relies on them refusing statements or `assume` in constant lengths,
# specification blocks and other item kinds; that refusal is checked on
# fixtures in source_assumption_cases.py, not proved.
ITEMS = {
    'makoto-syntax/src/parser.rs': ['stmt', 'spec_block_inner', 'assert_stmt', 'assume_stmt', 'hint',
                                    'proof_block_inner', 'proof_step', 'proof_if', 'proof_match', 'index_suffix',
                                    'array_expr'],
    'makoto-front/src/proof.rs': ['proof_steps', 'proof_steps_inline', 'proof_step', 'ghost_assert',
                                  'assert_forall', 'proof_if'],
    'makoto-front/src/patterns.rs': ['check_patterns'],
    'makoto-front/src/spec.rs': ['spec_patterns', 'spec_block'],
    'makoto-front/src/consts.rs': ['eval_array_len', 'fn eval(&mut self, e: &ast::Expr, expected: Option<&Ty>) -> R<(Ty, CValue)> {'],
    'makoto-front/src/body.rs': ['emit', 'sub_block'],
    'makoto-front/src/exec.rs': ['exec_at', 'exec_operand', 'exec_operand_at', 'dead', 'exec', 'exec_place',
                                 'index_place',
                                 'exec_place_or_temp', 'exec_read_place', 'exec_binary', 'exec_operand_list',
                                 'exec_array', 'exec_struct', 'exec_if', 'finish_branch', 'exec_branch_block',
                                 'exec_match', 'exec_block', 'exec_call', 'exec_intrinsic', 'exec_user_call',
                                 'exec_typed_call', 'exec_borrow', 'exec_stmt', 'exec_let', 'exec_assign',
                                 'exec_while', 'exec_return', 'exec_fn_body'],
    'makoto-front/src/env.rs': ['collect_module'],
    'makoto-front/src/items.rs': ['lower_fn', 'lower_lemma'],
    'makoto-front/src/lib.rs': ['elaborate'],
}
SHAPE = 'df4b2853887601397b55db7c8951ce6c2ba4cb957270bee088101a749b9304cf'

# (Lean flag, production text, recognized weakening). Each production text must
# occur exactly once in the bound source.
RULES = [
    # Proof steps (front end, proof.rs and items.rs).
    ('assumeIsRecorded', 'ProofStepKind::Assume(e) => Ok(GhostKind::Assume { prop: self.spec_bool(&e.expr, m)? })',
     'ProofStepKind::Assume(e) => Ok(GhostKind::Assert { prop: self.spec_bool(&e.expr, m)?, hint: Hint::Auto })'),
    ('assertBody', 'Ok(GhostKind::AssertBy { prop: prop?, steps: steps? })',
     'Ok(GhostKind::AssertBy { prop: prop?, steps: Vec::new() })'),
    ('forallBody', 'Ok(GhostKind::AssertForall { binders, guard, prop, steps })',
     'Ok(GhostKind::AssertForall { binders, guard, prop, steps: Vec::new() })'),
    ('trueBranch', 'then_steps: then_steps?', 'then_steps: Vec::new()'),
    ('falseBranch', 'else_steps: else_steps?', 'else_steps: Vec::new()'),
    ('allArms', 'for (a, pattern) in pm.arms.iter().zip(spats) {',
     'for (a, pattern) in pm.arms.iter().zip(spats).take(1) {'),
    ('allSteps', 'for st in &pb.steps {', 'for st in pb.steps.iter().take(1) {'),
    ('axiomAbsentBody', 'LemmaSrc::Axiom(_) => None,', 'LemmaSrc::Axiom(_) => Some(Vec::new()),'),
    # Executable statements and blocks (exec.rs).
    ('execAssume', 'self.emit(StmtKind::Ghost(GhostKind::Assume { prop }), span);',
     'self.emit(StmtKind::Ghost(GhostKind::Assert { prop, hint: Hint::Auto }), span);'),
    ('execAssert', 'let k = self.ghost_assert(a, SMode::body())?;\n                self.emit(StmtKind::Ghost(k), span);',
     'let k = self.ghost_assert(a, SMode::body())?;\n                let _ = k;'),
    ('execProof', 'for g in steps {\n                    self.emit(StmtKind::Ghost(g.kind), g.span);',
     'for g in steps.into_iter().take(1) {\n                    self.emit(StmtKind::Ghost(g.kind), g.span);'),
    ('blockStatements', 'pos: Pos2) -> Ex {\n        for s in &b.stmts {',
     'pos: Pos2) -> Ex {\n        for s in b.stmts.iter().take(1) {'),
    ('bodyStatements', 'let ret = self.fn_ret();\n        for s in &b.stmts {',
     'let ret = self.fn_ret();\n        for s in b.stmts.iter().take(1) {'),
    ('blockExpr', 'let r = self.exec_block(b, hint, pos);',
     'let r: Ex = Ok(Some(op_val(unit_op(), Ty::Unit)));'),
    ('ifThen', 'self.emit(StmtKind::If { cond, then_block, else_block }, i.span);',
     'self.emit(StmtKind::If { cond, then_block: Vec::new(), else_block }, i.span);'),
    ('ifElse', 'let (else_block, else_reach, b) = self.sub_block(',
     'let (_, else_reach, b) = self.sub_block('),
    ('matchArms', 'arms.push(SwitchArm { pattern, body });', 'arms.push(SwitchArm { pattern, body: Vec::new() });'),
    ('whileHead', 'self.emit(StmtKind::While { head, cond, invariants, decreases, body }, span);',
     'self.emit(StmtKind::While { head: Vec::new(), cond, invariants, decreases, body }, span);'),
    ('whileBody', 'let (body, _reach, r) = self.sub_block(', 'let (_, _reach, r) = self.sub_block('),
    ('shortCircuitRhs', 'let (rhs_block, rhs_reach, rhs_val) = self.sub_block(',
     'let (_, rhs_reach, rhs_val) = self.sub_block('),
    # Block assembly (body.rs).
    ('emitPush', 'self.cur.push(Stmt { kind, site: Site(0), span });', 'let _ = Stmt { kind, site: Site(0), span };'),
    ('subBlockResult', 'let block = std::mem::replace(&mut self.cur, saved);',
     'let block: Vec<Stmt> = { self.cur = saved; Vec::new() };'),
    # Item tables (env.rs, items.rs, lib.rs).
    ('registerLemma', 'self.lemmas.push(LemmaRec { src, name: l.name.name.clone(), kind: LemmaSrc::Lemma(l), sig: Lazy::Todo });',
     'let _ = LemmaRec { src, name: l.name.name.clone(), kind: LemmaSrc::Lemma(l), sig: Lazy::Todo };'),
    ('registerAxiom', 'self.lemmas.push(LemmaRec { src, name: a.name.name.clone(), kind: LemmaSrc::Axiom(a), sig: Lazy::Todo });',
     'let _ = LemmaRec { src, name: a.name.name.clone(), kind: LemmaSrc::Axiom(a), sig: Lazy::Todo };'),
    ('registerFn', 'let idx = self.fns.len();\n                        self.fns.push(FnRec {',
     'let idx = self.fns.len();\n                        drop(FnRec {'),
    ('fnBody', 'let mut body = std::mem::take(&mut icx.cur);', 'let mut body: Vec<Stmt> = Vec::new();'),
    ('keepLemma', 'Ok(l) => lemmas.push(l),', 'Ok(l) => drop(l),'),
    ('keepFn', '                fns.push(f);\n', '                drop(f);\n'),
]
# The weakenings are recognized and reverted here; they are never compiled.


def signature_item(source, signature):
    """The complete item whose header line is exactly this signature."""
    starts = [m.start() for m in re.finditer(re.escape(signature), source)]
    if len(starts) != 1:
        raise ValueError(f'expected exactly one Rust item {signature}')
    depth = 0
    for token in TOKENS.finditer(source, starts[0]):
        depth += {'{': 1, '}': -1}.get(token[0], 0)
        if token[0] == '}' and depth == 0:
            return source[starts[0]:token.end()].strip()
    raise ValueError(f'unterminated Rust item {signature}')


def sources():
    units = []
    for path, names in ITEMS.items():
        raw = (CRATES/path).read_text()
        for name in names:
            body = signature_item(raw, name) if name.startswith('fn ') else item(raw, name)
            units.append(f'// {path}::{name}\n' + body)
    return '\n'.join(units)


def extract(source):
    flags = []
    for name, original, replacement in RULES:
        if source.count(replacement) == 1 and source.count(original) == 0:
            flags.append((name, 'false'))
            source = source.replace(replacement, original)
        elif source.count(original) == 1 and source.count(replacement) == 0:
            flags.append((name, 'true'))
        else:
            raise ValueError(f'unknown or ambiguous {name} rule')
    digest = hashlib.sha256(source.encode()).hexdigest()
    if digest != SHAPE:
        raise ValueError(f'source item lowering changed ({digest}); review parser, front end and traversal')
    return '\n'.join(['-- Generated by source_assumptions.py: one flag per reviewed front-end text snippet.',
                      'namespace NativeProof.SourceAssumptionRules', '',
                      *(f'def {k} : Bool := {v}' for k, v in flags), '',
                      'end NativeProof.SourceAssumptionRules', ''])


SHAPE_CONTROLS = [
    # A new proof-step constructor, a dropped failure flag and a filtered item
    # table must all be reviewed even though no flag recognizes them.
    ('ProofStepKind::Call(lc) => self.lemma_call(lc, st.span, m),',
     'ProofStepKind::Call(lc) => self.lemma_call(lc, st.span, m),\n            ProofStepKind::Hidden(_) => Ok(GhostKind::Assert { prop: Spec::new(SpecKind::Bool(true), Ty::Bool, st.span), hint: Hint::Auto }),'),
    ('Err(()) => failed = true,\n            }\n        }\n        if failed {\n            Err(())',
     'Err(()) => {}\n            }\n        }\n        if failed {\n            Err(())'),
    ('for item in &tree.items {', 'for item in tree.items.iter().filter(|i| i.vis.is_pub()) {'),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--mutations', action='store_true')
    args = parser.parse_args()
    original = sources()
    lifted = extract(original)
    if args.write:
        OUTPUT.write_text(lifted)
    elif OUTPUT.read_text() != lifted:
        raise ValueError('regenerate the source proof block rules')
    print(f'Matched {len(RULES)} front-end rules and the reviewed shape of {sum(map(len, ITEMS.values()))} Rust functions.')
    if args.mutations:
        for old, new in SHAPE_CONTROLS:
            if original.count(old) != 1:
                raise ValueError(f'ambiguous shape control: {old}')
            try:
                extract(original.replace(old, new))
            except ValueError as e:
                if 'source item lowering changed' not in str(e):
                    raise
            else:
                raise ValueError(f'shape control accepted: {new}')
        print(f'Refused {len(SHAPE_CONTROLS)} unrecognized front-end changes.')
        proof = 'SourceAssumptions'
        check_mutations(original, extract, OUTPUT.name, [OUTPUT.stem, proof], [(a, b, proof) for _, a, b in RULES])
        print(f'Each of the {len(RULES)} flag toggles made {proof} fail to compile.')


if __name__ == '__main__':
    main()
