"""Lift every admitted inlined length-prefix store, copy call and cursor return of put_span."""
from length_write import Trace, arith, lit
from macho import require
from release import container_bulk, container_writers, memory_domains
from release.link_slot_memory_tags import AtInstruction


class SpanTrace(Trace):
    def __init__(self, count, compact):
        super().__init__(count, 'fit', compact)
        self.digits = []

    def store(self, offset, value, size, continuation=False):
        super().store(offset, value, size, continuation)
        self.digits.extend((value.shift+8*j, continuation) for j in range(size))


def lift(start, body, imports, *, path_conditions=None):
    r = AtInstruction(start, body)
    container_bulk.preflight(r, False)
    rows, guards = [], []
    for k in range(11):
        compact = k > 0
        t = SpanTrace(k if compact else 1, compact)
        regs = {1:'src', 2:t.value, 8:t.start, 9:lit(int(compact)), 10:t.end,
                11:'data',12:arith(t.end,'-',t.start),19:t.value}
        container_writers.execute(r,t,'put_span',int(compact),False,False,False,(0x90,0x13c,regs))
        require((regs[1],regs[2],regs[10],regs[11],regs[19]) == ('src',t.value,t.end,'data',t.value),
                'span prefix clobbered the copy operands')
        rows.append(t.digits)
        guards.append(t.lemma('path'+str(k)))
        if path_conditions is not None:
            path_conditions.append('def prefix'+str(k)+' (v pos lim : Int) : Prop :=\n  '+
                                   (' ∧\n  '.join(t.guards) or 'True'))
    container_bulk.copy_tail(r, False, imports)
    guards.extend(memory_domains.bulk_path(r,False,positive,0x1d0) for positive in (False,True))
    if path_conditions is not None:
        for positive in (False,True):
            decls,goals = memory_domains.bulk_path(r,False,positive,0x1d0,predicates=True)
            path_conditions.append('\n'.join([f'def copy{int(positive)} (out outLen atByte src srcLen n : Nat) : Prop :=',
                                               *decls,'  '+' ∧ '.join(goals)]))
    return rows,guards,r.seen


def rows_module(rows, guards, length_model):
    table = '['+','.join('['+','.join(f'({bits},{str(cont).lower()})' for bits,cont in digits)+']'
                         for digits in rows)+']'
    source = ['import SpanPrefixSource', 'namespace Norito.Release.SpanRows',
              'set_option maxHeartbeats 2000000', 'set_option linter.unusedVariables false',
              'set_option linter.unusedSimpArgs false', 'def W : Nat := 2^64',
              'def wadd (a b : Nat) := if a+b < W then a+b else a+b-W',
              'def wsub (a b : Nat) := if b ≤ a then a-b else W+a-b', length_model, *guards,
              f'def lanes : List (List (Nat × Bool)) := {table}',
              '''def octet (lane : Nat × Bool) (n : Nat) :=
  let v := n / 2^lane.1
  if lane.2 then 128+v%128 else v%256
def machineWidth (compact : Bool) (n : Nat) :=
  if compact then (if n < 128 then 1 else nativeWidthLoop n 1) else 8
theorem sameGroups (n : Nat) : groups n = SpanPrefix.groups n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [groups,SpanPrefix.groups]
    split <;> rename_i cond
    · simp [cond]
    · simp [cond,ih (n/128) (by omega)]
theorem width (compact : Bool) (n : Nat) : machineWidth compact n = SpanPrefix.width compact n := by
  cases compact <;> simp [machineWidth,SpanPrefix.width,width_normal,sameGroups]
def byte (compact : Bool) (n j : Nat) : BitVec 8 :=
  let index := if compact then machineWidth true n else 0
  BitVec.ofNat 8 (octet ((lanes[index]!)[j]!) n)
theorem smallDigit (c : Bool) (n j : Nat) : SpanPrefix.digit c n j < 256 := by
  cases c <;> simp only [SpanPrefix.digit,Bool.false_eq_true,if_false,if_true]
  · omega
  · split <;> omega''']
    for k in range(11):
        count = k or 8
        low = 128**(k-1) if k > 1 else 0
        high = min(128**k,2**64) if k else 2**64
        compact = str(bool(k)).lower()
        source += [f'theorem bytes{k} (n j : Nat) (lo : {low} ≤ n) (hi : n < {high}) (lt : j < {count}) :',
                   f'    (byte {compact} n j).toNat = SpanPrefix.digit {compact} n j := by']
        if k:
            source += [f'  have h : SpanPrefix.groups n = {k} := SpanPrefix.groups_range n {k} (by decide) '
                       f'(by {"left; rfl" if k==1 else "right; exact lo"}) (by omega)']
        choices = ' ∨ '.join(f'j={j}' for j in range(count))
        source += [f'  rcases (show {choices} by omega) with '+' | '.join('hidx' for _ in range(count)),
                   '  all_goals subst j; simp [byte,width,SpanPrefix.width,lanes,octet,SpanPrefix.digit'+
                   (',h' if k else '')+'] <;> omega']
    source += ['theorem exactByte (c : Bool) (n j : Nat) (bounded : n < 2^64) (room : j < machineWidth c n) :',
               '    (byte c n j).toNat = SpanPrefix.digit c n j := by','  cases c',
               '  · exact bytes0 n j (by omega) bounded room','  · rw [width] at room',
               '    change j < SpanPrefix.groups n at room']
    for k in range(1,11):
        bound = min(128**k,2**64)
        if k != 10:
            source.append(f'    by_cases hi{k} : n < {bound}')
        source += [f'    {"· " if k<10 else ""}have h := SpanPrefix.groups_range n {k} (by decide) '
                   f'(by {"left; rfl" if k==1 else "right; omega"}) (by omega)',
                   f'    {"  " if k<10 else ""}exact bytes{k} n j (by omega) (by omega) (by omega)']
    source += ['#print axioms exactByte','end Norito.Release.SpanRows']
    return '\n'.join(source)+'\n'


def path_module(conditions):
    lines = ['import SpanRows', 'namespace Norito.Release.SpanPath', 'open SpanRows',
             'set_option linter.unusedVariables false', *conditions,
             'def prefixTable : List (Int → Int → Int → Prop) := ['+
             ','.join(f'prefix{k}' for k in range(11))+']',
             '''def reached (out lim pos src n : Nat) (c : Bool) :=
  let w := machineWidth c n
  (prefixTable[if c then w else 0]! n pos lim) ∧
  (if n=0 then copy0 out lim (pos+w) src n n else copy1 out lim (pos+w) src n n)
theorem admitted (out lim pos src n : Nat) (c : Bool) (bounded : n < 2^64)
    (fits : pos+machineWidth c n+n ≤ lim)
    (mapped : out+lim < 2^64 ∧ src+n < 2^64)
    (sep : src+n ≤ out ∨ out+lim ≤ src) : reached out lim pos src n c := by
  constructor
  · cases c
    · exact path0 n pos lim (by omega) (by omega) (by omega) (by change pos+8+n ≤ lim at fits; omega)
    · change prefixTable[machineWidth true n]! n pos lim
      rw [width]; change prefixTable[SpanPrefix.groups n]! n pos lim
      rw [width] at fits
      change pos+SpanPrefix.groups n+n ≤ lim at fits''']
    for k in range(1,11):
        if k < 10:
            lines.append(f'      by_cases b{k} : n < {128**k}')
        indent = '      ' if k==10 else '        '
        lines.append('      '+('' if k==10 else '· ')+f'have g := SpanPrefix.groups_range n {k} (by decide) '
                     f'(by {"left; rfl" if k==1 else "right; omega"}) (by omega)')
        lines += [indent+'rw [g]',indent+f'exact path{k} n pos lim (by omega) (by omega) (by omega) (by omega)']
    lines += ['''  · by_cases zero : n=0
    · rw [if_pos zero]
      exact bulk_0_0 out lim _ src n n mapped.1 mapped.2 (by omega) (by omega) (by omega) (by omega) zero
    · rw [if_neg zero]
      exact bulk_0_1 out lim _ src n n mapped.1 mapped.2 (by omega) (by omega) (by omega) (by omega) (by omega)
end Norito.Release.SpanPath''']
    return '\n'.join(lines)+'\n'
