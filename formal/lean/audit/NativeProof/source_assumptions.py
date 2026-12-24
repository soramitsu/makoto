"""Reviewed text bindings for the 0.1 parser and front end in SourceAssumptions.lean.

SourceAssumptions.lean proves a statement over a modeled list of items (lemmas,
Axiom items and function bodies with nested proof steps and hand-chosen
executable pieces). ParsedAssumptions.lean separately maps projected syntax
to those items. This script binds the model to Rust source as text. Each entry of RULES is a
snippet that must occur exactly once in the listed items, and its presence sets
one Boolean of SourceAssumptionRules.lean. The syntax and profile functions
contribute only to the digest. A recognized textual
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
    # The shared parser marks const functions separately from ordinary
    # functions and preserves import braces even around a single name.
    # The 0.1 gate rejects both forms before module collection can divert a
    # function from the ordinary table or expand a group of imported names.
    'makoto-syntax/src/ast.rs': ['names'],
    'makoto-syntax/src/parser.rs': ['item', 'fn_item', 'check_role', 'use_item',
                                    'block_of', 'exec_block_inner', 'stmt', 'let_stmt', 'while_stmt', 'loop_rest',
                                    'spec_block_inner', 'assert_stmt', 'assume_stmt', 'hint',
                                    'proof_block_inner', 'proof_step', 'proof_if', 'proof_match', 'index_suffix',
                                    'array_expr', 'check_attrs'],
    # Loading a 0.1 package rejects generic items before the lowering loops
    # can skip a template. It also rules out alternative lowering paths such
    # as destructuring bindings and pattern conditions. int_suffix refuses
    # arbitrary-precision literals in expressions and patterns, whose lowering
    # is outside this model.
    'makoto-syntax/src/profile.rs': ['constructs_beyond_0_1', 'unsupported', 'other', 'int_suffix', 'item', 'generics',
                                     'block', 'stmt', 'assert', 'proof_block', 'proof_if', 'expr', 'if_expr', 'pattern', 'attrs'],
    'makoto-front/src/load.rs': ['load'],
    'makoto-front/src/mono.rs': ['collect_generics', 'template', 'lemma_template'],
    'makoto-front/src/proof.rs': ['proof_steps', 'proof_steps_inline', 'proof_step', 'ghost_assert',
                                  'assert_forall', 'proof_if'],
    'makoto-front/src/patterns.rs': ['check_patterns'],
    'makoto-front/src/spec.rs': ['spec_patterns', 'spec_block'],
    # Initializers, lengths and scratch capacities start outside a const
    # function, with no locals. The const function table is empty in 0.1, so type
    # synthesis cannot find a const function and the dry check has no bodies.
    # Evaluation rejects calls before invocation, even in an untaken arm.
    # Execution of 0.2 const functions is outside this model.
    'makoto-front/src/consts.rs': ['eval_const_item', 'eval_array_len', 'eval_scratch_capacity',
                                   'eval_at', 'synth', 'eval_if',
                                   'fn eval(&mut self, e: &ast::Expr, expected: Option<&Ty>) -> R<(Ty, CValue)> {'],
    'makoto-front/src/consts/functions.rs': ['check_const_functions', 'new', 'local', 'call_type', 'call'],
    'makoto-front/src/body.rs': ['emit', 'sub_block', 'number_sites', 'number_block', 'number_ghost_kind', 'number_steps'],
    'makoto-front/src/exec.rs': ['exec_at', 'exec_operand', 'exec_operand_at', 'dead', 'exec', 'place_root', 'exec_place',
                                 'index_place',
                                 'exec_place_or_temp', 'exec_read_place', 'exec_binary', 'exec_operand_list',
                                 'exec_array', 'exec_struct', 'exec_struct_of', 'exec_if', 'finish_branch', 'exec_branch_block',
                                 'exec_match', 'exec_block', 'exec_call', 'exec_intrinsic', 'exec_user_call',
                                 'exec_typed_call', 'exec_borrow', 'exec_stmt', 'exec_let', 'exec_assign',
                                 'exec_while', 'exec_return', 'exec_fn_body'],
    'makoto-front/src/env.rs': ['v02', 'with_origins', 'files_of', 'collect_module', 'collect_uses'],
    'makoto-front/src/items.rs': ['lower_fn', 'lower_lemma'],
    # D-207 moved loading and elaboration to the carried-std entry point.
    # Its reachability filter is for effect facts only. The whole function
    # table must still reach Ukehi, including uncharged definitions.
    'makoto-front/src/lib.rs': ['check_package', 'check_linked_package', 'check_linked_package_as',
                                'check_linked_package_with_std', 'check_linked_package_with_origins',
                                'check_linked_package_with_carried_std', 'elaborate', 'assemble',
                                'assemble_program', 'finish'],
    'makoto-front/src/intrinsics.rs': ['append'],
}
SHAPE = '3bc7cec732c0a4314a65ea2ceb7c08eb536a1eff6d4bb93afac8ad388a768141'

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
    ('lemmaProof', 'entry.append(&mut steps);', 'drop(steps);'),
    # Executable statements and blocks (exec.rs).
    ('execAssume', 'self.emit(StmtKind::Ghost(GhostKind::Assume { prop }), span);',
     'self.emit(StmtKind::Ghost(GhostKind::Assert { prop, hint: Hint::Auto }), span);'),
    ('execAssert', 'let k = self.ghost_assert(a, SMode::body())?;\n                self.emit(StmtKind::Ghost(k), span);',
     'let k = self.ghost_assert(a, SMode::body())?;\n                let _ = k;'),
    ('execProof', 'for g in steps {\n                    self.emit(StmtKind::Ghost(g.kind), g.span);',
     'for g in steps.into_iter().take(1) {\n                    self.emit(StmtKind::Ghost(g.kind), g.span);'),
    ('blockStatements', 'let first = self.locals.len();\n        for s in &b.stmts {',
     'let first = self.locals.len();\n        for s in b.stmts.iter().take(1) {'),
    ('bodyStatements', 'let ret = self.fn_ret();\n        for s in &b.stmts {',
     'let ret = self.fn_ret();\n        for s in b.stmts.iter().take(1) {'),
    ('blockExpr', 'let r = self.exec_block(b, hint, pos);',
     'let r: Ex = Ok(Some(op_val(unit_op(), Ty::Unit)));'),
    ('ifThen', 'self.emit(StmtKind::If { cond, then_block, else_block }, i.span);',
     'self.emit(StmtKind::If { cond, then_block: Vec::new(), else_block }, i.span);'),
    ('ifElse', 'let (else_block, else_reach, b) = self.sub_block(',
     'let (_, else_reach, b) = self.sub_block('),
    ('matchArms', 'arms.push(SwitchArm { pattern, body });', 'arms.push(SwitchArm { pattern, body: Vec::new() });'),
    ('whileHead', 'self.emit(StmtKind::While { head, cond, invariants, decreases, body, unroll: w.unroll }, span);',
     'self.emit(StmtKind::While { head: Vec::new(), cond, invariants, decreases, body, unroll: w.unroll }, span);'),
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
    ('for item in &tree.items {\n                let src = Src {',
     'for item in tree.items.iter().filter(|i| i.vis.is_pub()) {\n                let src = Src {'),
    # Check the dispatch and assembly boundaries that surround the modeled
    # items, including both sides of the 0.1 template exclusion.
    ('crate::LanguageProfile::V0_1 => makoto_syntax::profile::constructs_beyond_0_1(&tree),',
     'crate::LanguageProfile::V0_1 => Vec::new(),'),
    # Keep an ordinary body out of the separate constant function table,
    # and require the 0.1 profile diagnostics before either item is lowered.
    ('f.constant = Some(token);', 'f.constant = None;'),
    ('UseNames::Group { names, span }', 'UseNames::One(names.remove(0))'),
    ('self.other(codes::UNEXPECTED_TOKEN, s, "constant functions");', 'return;'),
    ('self.other(codes::UNEXPECTED_TOKEN, *span, "grouped imports");', 'return;'),
    ('ItemKind::Fn(f) if f.constant.is_some() => {', 'ItemKind::Fn(f) if f.body.is_some() => {'),
    ('UseNames::One(name) => std::slice::from_ref(name),', 'UseNames::One(_) => &[],'),
    ('in_function: false,', 'in_function: true,'),
    ('if !self.env.v02() || c.generics.is_some() || self.local(&c.callee).is_some() {',
     'if c.generics.is_some() || self.local(&c.callee).is_some() {'),
    ('ExprKind::Block(b) if self.in_function => self.const_block(b, expected),',
     'ExprKind::Block(b) => self.const_block(b, expected),'),
    ('check_linked_package_as(LanguageProfile::V0_1, files, options, linked)',
     'check_linked_package_as(LanguageProfile::V0_2, files, options, linked)'),
    ('"err_only_on_alloc_failure" | "clear_registers" => self.out.push',
     '"err_only_on_alloc_failure" => self.out.push'),
    ('let Some(parts) = parts.filter(|_| !diags.has_errors()) else', 'let Some(parts) = parts else'),
    ('let out = FrontOutput { program, surface,',
     'let mut program = program; program.fns.retain(|f| !carried.contains(&f.name.module));\n'
     '    let out = FrontOutput { program, surface,'),
    ('if env.lemma_template(i) {', 'if i == 0 || env.lemma_template(i) {'),
    ('if env.fns[i].template() {', 'if i == 0 || env.fns[i].template() {'),
    ('fns.extend(parts.fns);', 'fns.extend(parts.fns.into_iter().skip(1));'),
    ('lemmas: parts.lemmas,', 'lemmas: Vec::new(),'),
    ('list.push((&fi.value, Some(fty)));', 'let _ = (&fi.value, Some(fty));'),
    # Arbitrary-precision literals belong to 0.2. A cast that changes no type
    # still evaluates its operand exactly once.
    ('self.other(Unsupported::WideIntegers.code(), span, "arbitrary-precision integer literals")', ''),
    ('self.int_suffix(t, e.span);', 'let _ = t;'),
    ('self.int_suffix(t, p.span);', 'let _ = t;'),
    ('_ if to == t => return Ok(op_val(o, to)),', '_ if to == t => { self.cur.clear(); return Ok(op_val(o, to)) }'),
    # A diverging base must diagnose the next index. The length of a
    # repeated array must be checked even when the element diverges.
    ('self.dead(index.span);\n            return Err(());', 'return Ok(None);'),
    ('let n = self.env.eval_array_len(self.cx, len)?;\n                let et = match hint {',
     'let n = 0;\n                let et = match hint {'),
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
