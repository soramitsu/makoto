"""Lift the complete control flow and writes of Ukehi's outer goal printer."""
import argparse
import json
from pathlib import Path
import re

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / 'crates/ukehi/src/term.rs'
OUTPUT = HERE / 'StatementFrameSource.lean'
STRING = r'"(?:[^"\\]|\\.)*"'


def quoted(rust):
    return json.dumps(json.loads(rust), ensure_ascii=False)


def function(source, name):
    start = rf'^([ \t]*)pub(?:\(crate\))? fn {name}(?:<[^>]+>)?\('
    matches = list(re.finditer(start, source, re.M))
    if len(matches) != 1:
        raise ValueError(f'expected one Rust {name}')
    match = matches[0]
    tail = source[match.start():]
    end = re.search(rf'^{match[1]}\}}$', tail, re.M)
    if end is None:
        raise ValueError(f'unterminated Rust {name}')
    return tail[:end.start()].strip()


class Lines:
    def __init__(self, body):
        self.lines = [s.strip() for s in body.splitlines() if s.strip()]

    def take(self, pattern):
        if not self.lines:
            raise ValueError(f'missing Rust instruction matching {pattern!r}')
        line = self.lines.pop(0)
        match = re.fullmatch(pattern, line)
        if match is None:
            raise ValueError(f'unrecognized Rust frame instruction {line!r}, expected {pattern!r}')
        return match.groups()

    def exact(self, line):
        self.take(re.escape(line))

    def block(self, stop):
        body = []
        while self.lines and self.lines[0] != stop:
            body.append(self.lines.pop(0))
        self.exact(stop)
        return body


def writes(instructions, context):
    result = []
    for line in instructions:
        literal = re.fullmatch(r'p\.push_str\((' + STRING + r')\);', line)
        if literal:
            result.append('let out := out ++ ' + quoted(literal[1]))
        elif line == 'p.push_str(indent);' and context != 'binder':
            result.append('let out := out ++ indent')
        elif line == 'p.push_str(&n);' and context == 'binder':
            result.append('let out := out ++ n')
        elif line == 'p.carrier(c);' and context == 'binder':
            result.append('let out := out ++ (← printCarrier c)')
        elif line == 'names.push(n);' and context == 'binder':
            result.append('let names := names ++ [n]')
        elif line == 'p.term(h)?;' and context == 'hyp':
            result.append('let out := out ++ (← printTerm h)')
        elif line == 'p.term(claim)?;' and context == 'claim':
            result.append('let out := out ++ (← printTerm claim)')
        elif context == 'hyp' and (fmt := re.fullmatch(
                r'p\.push_str\(&format!\((' + STRING + r'), k \+ ([0-9]+)\)\);', line)):
            split = json.loads(fmt[1]).split('{}')
            if len(split) != 2 or any('{' in s or '}' in s for s in split):
                raise ValueError('unrecognized Rust premise index format')
            before, after = (json.dumps(s, ensure_ascii=False) for s in split)
            result.append(f'let out := out ++ {before} ++ toString (k + {int(fmt[2])}) ++ {after}')
        else:
            raise ValueError(f'unrecognized {context} instruction {line!r}')
    return result


def extract(source):
    for name, body in {
        'new': 'pub fn new() -> Printer { Printer { out: String::new(), scope: Vec::new(), next_z: 0, next_witness: 1, next_let: 0 }',
        'finish': 'pub fn finish(self) -> String { self.out',
        'push_str': 'pub fn push_str(&mut self, s: &str) { self.out.push_str(s);',
    }.items():
        if ' '.join(function(source.split('impl Printer {', 1)[1], name).split()) != body:
            raise ValueError(f'unrecognized Printer::{name}')
    wrapper = ' '.join(function(source, 'goal_statement').split())
    if wrapper != ('pub fn goal_statement( binders: &[(Bv, Carrier)], hyps: &[Term], claim: &Term, '
                   ') -> Result<(String, Vec<String>), PrintError> { '
                   'goal_statement_parts(binders.iter().map(|(b, c)| (b, c)), hyps.iter(), claim)'):
        raise ValueError('unrecognized goal_statement adapter')
    body = function(source, 'goal_statement_parts')
    head = re.fullmatch(r"pub\(crate\) fn goal_statement_parts<'a>\(\s*"
                        r"binders: impl ExactSizeIterator<Item = \(&'a Bv, &'a Carrier\)>,\s*"
                        r"hyps: impl Iterator<Item = &'a Term>,\s*claim: &Term,\s*"
                        r"\) -> Result<\(String, Vec<String>\), PrintError> \{(.*)", body, re.S)
    if not head:
        raise ValueError('unrecognized borrowed statement signature')
    src = Lines(head[1])
    src.exact('let mut p = Printer::new();')
    src.exact('let mut names = Vec::new();')
    src.exact('let has_binders = binders.len() != 0;')
    nonempty, empty = src.take(r'let indent = if has_binders \{ (' + STRING +
                               r') \} else \{ (' + STRING + r') \};')
    (invert,) = src.take(r'if (!?)has_binders \{')
    neg = '' if invert else '!'
    (before,) = src.take(r'p\.push_str\((' + STRING + r')\);')
    (binder_order,) = src.take(r'for \(b, c\) in binders(\.collect::<Vec<_>>\(\)\.into_iter\(\)\.rev\(\))? \{')
    src.exact('let n = p.open(b);')
    binder = writes(src.block('}'), 'binder')
    (after,) = src.take(r'p\.push_str\((' + STRING + r')\);')
    src.exact('}')
    (hyp_order,) = src.take(r'for \(k, h\) in hyps(\.collect::<Vec<_>>\(\)\.into_iter\(\)\.rev\(\))?\.enumerate\(\) \{')
    hyp = writes(src.block('}'), 'hyp')
    claim = writes(src.block('Ok((p.finish(), names))'), 'claim')
    if src.lines:
        raise ValueError(f'unconsumed frame instructions {src.lines!r}')
    bs = 'binders.reverse' if binder_order else 'binders'
    hs = 'hyps.reverse' if hyp_order else 'hyps'
    return '\n'.join([
        '-- Generated by statement_frame.py from crates/ukehi/src/term.rs.',
        'namespace NativeProof.StatementFrameSource', '',
        'variable {m : Type → Type} [Monad m] {B C T : Type}', '',
        'def binder (openName : B → m String) (printCarrier : C → m String)',
        '    (state : String × List String) (decl : B × C) : m (String × List String) := do',
        '  let (out, names) := state', '  let (b,c) := decl', '  let n ← openName b',
        *['  ' + line for line in binder], '  return (out, names)', '',
        'def premises (printTerm : T → m String) (indent : String) :',
        '    List T → Nat → String → m String', '  | [], _, out => pure out',
        '  | h :: rest, k, out => do', *['    ' + line for line in hyp],
        '    premises printTerm indent rest (k+1) out', '',
        'def run (openName : B → m String) (printCarrier : C → m String) (printTerm : T → m String)',
        '    (binders : List (B × C)) (hyps : List T) (claim : T) : m (String × List String) := do',
        f'  let indent := if binders.isEmpty then {quoted(empty)} else {quoted(nonempty)}',
        f'  let (out, names) ← if {neg}binders.isEmpty then do',
        f'    let (out, names) ← {bs}.foldlM (binder openName printCarrier) ({quoted(before)}, [])',
        f'    pure (out ++ {quoted(after)}, names)', '  else pure ("", [])',
        f'  let out ← premises printTerm indent {hs} 0 out', *['  ' + line for line in claim],
        '  return (out, names)', '', 'end NativeProof.StatementFrameSource', ''])


MUTATIONS = [
    ('if has_binders { "  " } else { "" }', 'if has_binders { "  " } else { " " }'),
    ('    if has_binders {\n', '    if !has_binders {\n'),
    ('p.push_str("∀");', 'p.push_str("∃");'),
    ('for (b, c) in binders {', 'for (b, c) in binders.collect::<Vec<_>>().into_iter().rev() {'),
    ('p.push_str(&n);\n            p.push_str(" : ");\n            p.carrier(c);',
     'p.carrier(c);\n            p.push_str(" : ");\n            p.push_str(&n);'),
    ('            names.push(n);', '            p.push_str("");'),
    ('p.push_str(",\\n");', 'p.push_str(",");'),
    ('hyps.enumerate()', 'hyps.collect::<Vec<_>>().into_iter().rev().enumerate()'),
    ('p.push_str(&format!("(h{} : ", k + 1));', 'p.push_str(&format!("(h{} : ", k + 0));'),
    ('p.push_str(") →\\n");', 'p.push_str(") ∧\\n");'),
    ('p.term(claim)?;\n    Ok((p.finish(), names))',
     'p.term(claim)?;\n    p.push_str("\\n");\n    Ok((p.finish(), names))'),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--mutations', action='store_true')
    args = parser.parse_args()
    source = SOURCE.read_text()
    generated = extract(source)
    if args.write:
        OUTPUT.write_text(generated)
    elif OUTPUT.read_text() != generated:
        raise ValueError('Rust goal frame changed; regenerate and review')
    if args.mutations:
        check_mutations(source, extract, OUTPUT.name, [OUTPUT.stem, 'StatementFrame'],
                        [(a, b, 'StatementFrame') for a, b in MUTATIONS])
        for old, new in [('p.term(h)?;', 'let _ = p.term(h);'),
                         ('p.term(claim)?;', 'let _ = p.term(claim);')]:
            if source.count(old) != 1:
                raise ValueError(f'missing unique mutation site {old!r}')
            try:
                extract(source.replace(old, new))
            except ValueError:
                continue
            raise ValueError('accepted discarded printing error')


if __name__ == '__main__':
    main()
