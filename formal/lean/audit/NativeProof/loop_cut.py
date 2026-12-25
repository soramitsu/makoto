"""Reviewed text bindings for the rules-1 loop cut in the current compiler.

LoopCut.lean proves a frame theorem and a conditional loop-cut simulation in a
hand-written local-slot semantics (see its module comment for the premises).
This script binds that model to the Rust source as text. Each entry of RULES
is a snippet that must occur exactly once in the listed items, and its
presence sets one of the 41 Booleans of LoopCutSource.lean: 30 snippets are in
`modified_set`, seven in the cut and allocator (`while_`, `alloc_at`) and four
in `enumerate_with` and the validator. A recognized textual weakening sets the
Boolean to false, and `--mutations` checks that compiling LoopCut.lean then
fails with an error located in that module (not the failure of a named
theorem). That shows the proof depends on each flag; the weakened Rust is never
compiled or run. SHAPE is the SHA-256 of the selected labeled text of the
listed items after reverting recognized weakenings; some items also supply
flags, while the Core declarations, the interpreter functions, the initialization mask,
`names::version` and `alloc` contribute only text to it. An unexpected change
to that text requires review of the model. The semantics itself is not
extracted. Shape controls check that changes no flag recognizes are detected.
The rules-1 gate rejects 0.2-only nodes, such as payload pattern binders,
breaks, drops, concurrent operations and arbitrary-precision integers, outside
the modeled semantics. The gate's type and operand checks are pinned with it.
"""
import argparse
import hashlib
from pathlib import Path

from assumption_ledger import item, TOKENS
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
CRATES = HERE.parents[3] / 'crates'
OUTPUT = HERE / 'LoopCutSource.lean'

# Complete items: Ukehi's cut, the initialization mask and allocator, the Core statement
# forms, the validator rules for a loop condition, and the interpreter's
# statement semantics. The Lean `Block` relation is meant to admit every
# caller-slot effect on normal completion of validated rules-1 Core;
# that was checked by comparing code, and these items are pinned as text only.
ITEMS = {
    'ukehi/src/symex.rs': ['modified_set', 'while_', 'alloc_at', 'alloc'],
    'ukehi/src/names.rs': ['version'],
    'ukehi/src/enumerate.rs': ['enumerate', 'enumerate_with', 'admit'],
    'ukehi/src/profile.rs': ['first_02_construct', 'hit', 'done', 'ty', 'program', 'operand', 'args', 'place',
                             'block', 'stmt'],
    # BigInt and BigUint are Copy scalars of the 0.2 carrier set.
    'makoto-core/src/ty.rs': ['is_02_head', 'mentions_02'],
    'makoto-core/src/exec.rs': ['StmtKind', 'SwitchArm', 'Pattern', 'Rvalue', 'Operand', 'Place', 'Arg',
                                'GhostKind', 'GhostArm', 'StmtKind::is_02', 'Rvalue::is_02', 'Intrinsic::is_02',
                                'Proj', 'Proj::is_02'],
    'makoto-core/src/host.rs': ['needs_external_runtime', 'is_02'],
    'makoto-validate/src/validate.rs': ['validate_partial', 'run', 'V::is_copy', 'is_copy_in',
                                        'operand', 'mismatch', 'stmt', 'loop_round'],
    # The interpreter now runs blocks on a stack of continuations. Include
    # both operand paths, scratch and shared loans and the commit of writes.
    # big_constant has no frame argument, so it cannot write a caller slot.
    'makoto-interp/src/exec.rs': ['switch_matches', 'enter', 'run_frames', 'loop_step', 'operand',
                                  'operand_slot', 'slot_value', 'bind_arguments', 'borrow_place', 'project',
                                  'read_place', 'write_place',
                                  'rvalue', 'big_constant', 'stmt', 'bind_args', 'complete_call', 'call', 'intrinsic',
                                  'ghost', 'ghost_steps', 'assert_forall'],
    'makoto-interp/src/builtins.rs': ['is_direct_intrinsic'],
    'makoto-interp/src/value.rs': ['Slot', 'Slot::value', 'Slot::take_value', 'Slot::value_mut', 'Slot::snapshot', 'Slot::shared_loan'],
}
# The complete modules also cover pointwise mask intersection, propagation
# of jumps out of nested loops and the ban on loops in compressed folds. A
# fold descends only through a Variant/Deref projection excluded by rules 1.
MODULES = ['ukehi/src/symex/initialization.rs', 'makoto-interp/src/exec/fold.rs']
SHAPE = 'df5c4f69814e1bb5380b6d31e3d07b0dbd1d8a04565c6b42f8811eee07a763c5'

# The WithLock arm repeats the loan walk. Mutate just the ordinary call
# arm so its flags keep their original meaning for the rules-1 theorem.
CALL = """StmtKind::Call { dst, args, .. } => {
                if let Some(d) = dst {
                    out.insert(*d);
                }
                for a in args {
                    match a {
                        Arg::Value(o) => op(o, out),
                        Arg::Mut(pl) => {
                            out.insert(pl.local);
                        }
                        Arg::Shared(_) | Arg::Scratch(_) | Arg::Const(_) => {}
                    }
                }
            }"""

# (Lean flag, production text, recognized weakening). Each production text must
# occur exactly once in the bound source. The weakenings are recognized and
# reverted here; they are never compiled.
RULES = [
    # modified_set (symex.rs).
    ('opMove', 'if let Operand::Move(l) = o {\n            out.insert(*l);',
     'if let Operand::Move(l) = o {\n            let _ = (l, &out);'),
    ('ghostLet', 'GhostKind::Let { dst, .. } => {\n                out.insert(*dst);',
     'GhostKind::Let { dst, .. } => {\n                let _ = dst;'),
    ('ghostProof',
     'GhostKind::AssertBy { steps, .. } | GhostKind::AssertForall { steps, .. } => steps.iter().for_each(|g| ghost(&g.kind, out)),',
     'GhostKind::AssertBy { .. } | GhostKind::AssertForall { .. } => {}'),
    ('ghostThen', 'then_steps.iter().chain(', 'then_steps.iter().take(0).chain('),
    ('ghostElse', '.chain(else_steps).for_each(', '.chain(else_steps.iter().take(0)).for_each('),
    ('ghostArms', 'GhostKind::Match { arms, .. } => arms.iter().flat_map(',
     'GhostKind::Match { arms, .. } => arms.iter().take(0).flat_map('),
    ('letDst', 'StmtKind::Let { dst, rv } => {\n                out.insert(*dst);',
     'StmtKind::Let { dst, rv } => {\n                let _ = dst;'),
    ('letUse', 'Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Some(o) => op(o, out),',
     'Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Some(o) => { let _ = o; }'),
    ('letUnary', 'Rvalue::Unary { arg, .. } | Rvalue::Cast { arg, .. } => op(arg, out),',
     'Rvalue::Unary { arg, .. } | Rvalue::Cast { arg, .. } => { let _ = arg; }'),
    ('letLeft', 'op(lhs, out);', 'let _ = lhs;'),
    ('letRight', 'op(rhs, out);', 'let _ = rhs;'),
    ('letAggregate', 'Rvalue::Struct { fields: xs, .. } | Rvalue::Array(xs) => xs.iter().for_each(|o| op(o, out)),',
     'Rvalue::Struct { fields: xs, .. } | Rvalue::Array(xs) => xs.iter().take(0).for_each(|o| op(o, out)),'),
    ('letRepeat', 'Rvalue::Repeat { elem, .. } => op(elem, out),', 'Rvalue::Repeat { elem, .. } => { let _ = elem; }'),
    ('boundsDst', 'StmtKind::BoundsCheck { dst, index, .. } => {\n                out.insert(*dst);',
     'StmtKind::BoundsCheck { dst, index, .. } => {\n                let _ = dst;'),
    ('boundsIndex', 'op(index, out);', 'let _ = index;'),
    ('assignRoot', 'out.insert(place.local);\n                op(src, out);', 'let _ = place;\n                op(src, out);'),
    ('assignSrc', 'op(src, out);', 'let _ = src;'),
    ('callDst', CALL, CALL.replace('out.insert(*d);', 'let _ = d;')),
    ('callValue', CALL, CALL.replace('Arg::Value(o) => op(o, out),', 'Arg::Value(o) => { let _ = o; }')),
    ('callMut', CALL, CALL.replace('out.insert(pl.local);', 'let _ = pl;')),
    ('ifCond', 'StmtKind::If { cond, then_block, else_block } => {\n                op(cond, out);',
     'StmtKind::If { cond, then_block, else_block } => {\n                let _ = cond;'),
    ('ifThen', 'modified_set(then_block, out);', 'let _ = then_block;'),
    ('ifElse', 'modified_set(else_block, out);', 'let _ = else_block;'),
    ('switchScrutinee', 'op(scrutinee, out);', 'let _ = scrutinee;'),
    ('switchPayload', 'if let Pattern::Some(Some(l)) = a.pattern {\n                        out.insert(l);',
     'if let Pattern::Some(Some(l)) = a.pattern {\n                        let _ = l;'),
    ('switchArms', 'modified_set(&a.body, out);', 'let _ = &a.body;'),
    ('whileCond', 'StmtKind::While { head, cond, body, .. } => {\n                op(cond, out);',
     'StmtKind::While { head, cond, body, .. } => {\n                let _ = cond;'),
    ('whileHead', 'modified_set(head, out);', 'let _ = head;'),
    ('whileBody', 'modified_set(body, out);', 'let _ = body;'),
    ('stmtGhost', 'StmtKind::Ghost(k) => ghost(k, out),', 'StmtKind::Ghost(_) => {}'),
    # The cut in while_ and the allocator (symex.rs).
    ('cutHead', 'modified_set(head, &mut modified);', 'let _ = (head, &mut modified);'),
    ('cutBody', 'modified_set(body, &mut modified);', 'let _ = (body, &mut modified);'),
    ('checkInit', 'if cut_mask.keeps(*l) && pre.cur.get(l.index()).is_some_and(|v| v.is_some()) {',
     'if pre.cur.get(l.index()).is_some_and(|v| v.is_some()) {'),
    ('pushCut', 'cut.push(*l);', 'let _ = l;'),
    ('clearUncut', '} else if let Some(c) = pre.cur.get_mut(l.index()) {\n                *c = None;',
     '} else if let Some(c) = pre.cur.get_mut(l.index()) {\n                let _ = c;'),
    ('allocCut', 'for l in &cut {', 'for l in cut.iter().take(0) {'),
    ('allocSetsCur', 'st.cur[l.index()] = Some(bv.var());', 'let _ = bv.var();'),
    # Validation of a loop condition (enumerate.rs, validate.rs).
    ('validated', 'makoto_validate::validate_partial(p)?;', 'let _ = makoto_validate::validate_partial(p);'),
    ('condIsBool', 'self.mismatch(s, "the loop condition", &t, &Ty::Bool);', 'let _ = t;'),
    ('boolIsCopy', 'Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint => true,',
     'Ty::Unit | Ty::Int(_) | Ty::BigInt | Ty::BigUint => true,'),
    ('copyMoveRefused', 'if copy {\n                        self.serr(E_EXEC_TYPING, s, format!("`Move` of {name}, whose type is Copy"));',
     'if false {\n                        self.serr(E_EXEC_TYPING, s, format!("`Move` of {name}, whose type is Copy"));'),
]


def select_item(raw, name):
    # Scope overloaded method names to the actual implementation, never the
    # public forwarding function or a similarly named method on another type.
    if '::' not in name:
        return item(raw, name)
    owner, method = name.split('::')
    header = {"V": "impl<'p> V<'p> {", "Slot": "impl Slot<'_> {"}.get(owner, f'impl {owner} {{')
    if raw.count(header) != 1:
        raise ValueError(f'expected one implementation for {owner}')
    start = raw.index(header)
    depth = 1
    for token in TOKENS.finditer(raw, start + len(header)):
        if token[0] == '{':
            depth += 1
        elif token[0] == '}':
            depth -= 1
            if not depth:
                return item(raw[start:token.end()], method)
    raise ValueError(f'unterminated implementation for {owner}')


def sources():
    units = []
    for path, names in ITEMS.items():
        raw = (CRATES/path).read_text()
        for name in names:
            units.append(f'// {path}::{name}\n' + select_item(raw, name))
    for path in MODULES:
        units.append(f'// {path}\n' + (CRATES/path).read_text())
    return '\n'.join(units)


def extract(source):
    flags = []
    # Restore recognized changes before checking shared sites such as CALL.
    changes = set()
    for name, original, replacement in RULES:
        if source.count(replacement) == 1 and original not in source:
            source = source.replace(replacement, original)
            changes.add(name)
    for name, original, replacement in RULES:
        if source.count(original) != 1 or replacement in source:
            raise ValueError(f'unknown or ambiguous {name} rule')
        flags.append((name, 'false' if name in changes else 'true'))
    digest = hashlib.sha256(source.encode()).hexdigest()
    if digest != SHAPE:
        raise ValueError(f'loop cut source changed ({digest}); review the modified set, cut, Core forms and semantics')
    return '\n'.join(['-- Generated by loop_cut.py: one flag per reviewed text snippet in Ukehi, enumeration and validation.',
                      'namespace NativeProof.LoopCutSource', '',
                      *(f'def {k} : Bool := {v}' for k, v in flags), '',
                      'end NativeProof.LoopCutSource', ''])


SHAPE_CONTROLS = [
    ('initialization::pre_head(head, body)', 'initialization::pre_head(head, &[])'),
    ('self.0.get(&l) != Some(&false)', 'self.0.get(&l) != Some(&true)'),
    ('prior.meet(mask)', 'prior.then(mask)'),
    ('pre.clone().then(effect)', 'effect'),
    ('if let Operand::Move(l) = o {\n        init.kill(*l);',
     'if let Operand::Move(l) = o {\n        init.generate(*l);'),
    ('Self::Borrowed(v) => Some(v.clone()),', 'Self::Borrowed(_) => None,'),
    ('(f.effects.is_empty() || stream && f.effects == [Effect::Alloc])', 'true'),

    # A projection exception for assignments, a skipped modified local, a new rvalue
    # carrying an operand and an interpreter write must be reviewed even though no
    # flag recognizes them.
    ('            StmtKind::Assign { place, src } => {\n                out.insert(place.local);',
     '            StmtKind::Assign { place, src } => {\n                if !place.proj.is_empty() { continue; }\n                out.insert(place.local);'),
    ('for l in &modified {', 'for l in modified.iter().skip(1) {'),
    ('    Repeat { elem: Operand, len: u32 },', '    Repeat { elem: Operand, len: u32 },\n    Splat(Operand),'),
    # Reject bypasses of the rules-1 gate and 0.2-only payload check.
    ('    admit(p, rules)?;', '    let _ = admit(p, rules);'),
    ('Rvalue::Variant { fields, .. } => !fields.is_empty(),', 'Rvalue::Variant { .. } => false,'),
    # A whole-slot copy must preserve the old value, and a completed call
    # must write back to its loaned root.
    ('        Some(self.snapshot())', '        self.take_value().map(Self::Val)'),
    ('*self = Self::Val((*v).clone());', '*self = Self::Val(Value::Unit);'),
    ('Proj::Field(_), Proj::Variant(1), Proj::Field(0), Proj::Deref',
     'Proj::Field(_), Proj::Field(0)'),
    ('fr.slots[l.index()] = std::mem::replace(&mut finals[k], Slot::Uninit);',
     'fr.slots[0] = std::mem::replace(&mut finals[k], Slot::Uninit);'),
    # A write to an unrelated slot in the interpreter's `Load`.
    ('            Rvalue::Load(pl) => Self::read_place(fr, pl),',
     '            Rvalue::Load(pl) => { fr.slots[0] = Slot::Uninit; Self::read_place(fr, pl) }'),
    # Arbitrary-precision types and constants must stay outside rules 1, and an
    # arbitrary-precision conversion must not write a caller slot.
    ('            Ty::BigInt | Ty::BigUint => true,\n            Ty::Box(_)', '            Ty::BigInt | Ty::BigUint => false,\n            Ty::Box(_)'),
    ('Operand::Const(ConstVal::BigInt { .. }) => self.hit(span, "an arbitrary-precision constant"),',
     'Operand::Const(ConstVal::BigInt { .. }) => {}'),
    ('return Ok(Slot::Val(Value::BigInt(n, *to == Ty::BigUint)));',
     'let big = *to == Ty::BigUint; fr.slots[0] = Slot::Uninit; return Ok(Slot::Val(Value::BigInt(n, big)));'),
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
        raise ValueError('regenerate the loop cut rules')
    print(f'Matched {len(RULES)} loop cut rules and the reviewed shape of {sum(map(len, ITEMS.values()))} Rust items and {len(MODULES)} complete modules.')
    if args.mutations:
        for old, new in SHAPE_CONTROLS:
            if original.count(old) != 1:
                raise ValueError(f'ambiguous shape control: {old}')
            try:
                extract(original.replace(old, new))
            except ValueError as e:
                if 'loop cut source changed' not in str(e):
                    raise
            else:
                raise ValueError(f'shape control accepted: {new}')
        print(f'Refused {len(SHAPE_CONTROLS)} unrecognized loop cut changes.')
        proof = 'LoopCut'
        check_mutations(original, extract, OUTPUT.name, [OUTPUT.stem, proof], [(a, b, proof) for _, a, b in RULES])
        print(f'Each of the {len(RULES)} flag toggles made {proof} fail to compile.')


if __name__ == '__main__':
    main()
