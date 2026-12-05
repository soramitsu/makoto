"""Generate per-block equivalences from actual reduced register arrays to ordered CRC lanes."""
from crc64_machine import branch_target, reductions, residual_groups
from flow import words


def physical_lanes(raw, blocks):
    code = words(raw)
    mini, _ = residual_groups(raw,blocks)
    rows = []
    for b in blocks:
        mode = str(b.copy).lower()
        prefix = 'copy' if b.copy else 'read'
        after = b.first+len(b.init)+len(b.words)
        p = branch_target(after-1,code[after-1])
        rows += [(p,mode,True,16, f'fromLive 16 (execute {mode} {prefix}Words)',prefix+'Block'),
                 (after,mode,False,8, f'fromLive 8 (merge8 {mode} {prefix}MergeWords)',prefix+'Merge'),
                 (after+len(b.merge)+3,mode,True,8,
                  f'fromLive 8 (execute8 {mode} {b.residual_skip} {prefix}Residual)',prefix+'ResidualBlock')]
    for i,m in enumerate(mini):
        mode = str(m.copy).lower()
        take = str(m.absorb).lower()
        rows += [(m.first+(m.absorb and m.count==1),mode,m.absorb,m.count,
                  f'Residual.decodedResidues {mode} {take} {m.count} small{i}Ops',f'small{i}Fold')]
    lines = ['import CrcLaneImage','namespace CrcLaneDecode',
             'open Makoto.Crc64 Makoto.Crc64Fold Norito.Crc64Machine Norito.Crc64Schedule CrcLanes',
             'set_option maxRecDepth 65536','set_option linter.unusedSimpArgs false',
             'structure Group where', '  copy : Bool', '  absorb : Bool','  n : Nat','  deriving DecidableEq, Inhabited',
             'def group : Nat → Option Group']
    for p,mode,take,n,_,_ in rows:
        lines.append(f'  | {p} => some ⟨{mode},{str(take).lower()},{n}⟩')
    lines += ['  | _ => none','def remW (w : Wide) := laneRemainder (lo w) (hi w)',
              'def fromLive (n : Nat) (s : Option Live) (v src : Nat → Wide) :=',
              '  s.map fun t => (List.range n).map fun i => remW ((t.ends[i]!).denote v src)',
              'def outputs : Nat → (Nat → Wide) → (Nat → Wide) → Option (List Word)']
    for p,_,_,_,codegen,_ in rows:
        lines.append(f'  | {p} => {codegen}')
    lines += ['  | _ => fun _ _ => none',
              'def left (g : Group) (v src : Nat → Wide) (i : Nat) : Word :=',
              '  remW (if 8 ≤ g.n then v ((lanes g.copy)[i]!) else (Residual.original g.copy g.absorb g.n i).denote v src)',
              'def right (g : Group) (v src : Nat → Wide) (i : Nat) : Word :=',
              '  remW (if 8 ≤ g.n then (if g.absorb then src i else v ((lanes g.copy)[i+g.n]!))',
              '        else (Residual.operand g.copy g.absorb g.n i).denote v src)',
              'def regList (g : Group) (r : Nat → Word) := (List.range g.n).map r',
              'def checked (p : Nat) (g : Group) := ∀ v src, outputs p v src =',
              '  some (joinLanes g.n (regList g (left g v src)) (regList g (right g v src)))']
    for p,mode,take,n,_,proof in rows:
        lines += [f'theorem raw{p} : checked {p} ⟨{mode},{str(take).lower()},{n}⟩ := by',
                  '  intro v src','  simp only [outputs,regList,joinLanes,List.zipWith_map,List.zipWith_self]']
        if n < 8:
            lines += [f'  exact Residual.decodedResidues_correct {proof} (by decide) v src']
        else:
            lines += [f'  rw [{proof}]','  apply congrArg some','  apply List.map_congr_left',
                      '  intro i member','  have bound := List.mem_range.mp member',
                      '  have finite : '+' ∨ '.join(f'i = {j}' for j in range(n))+' := by omega',
                      '  rcases finite with '+' | '.join('rfl' for _ in range(n))]
            if n==16:
                lines += ['  all_goals exact wire_lane _ _ v src']
            else:
                lines += ['  all_goals exact '+('(eight_remainders _ 0 _ v src).2' if take else '(eight_remainders _ _ 0 v src).1')]
    lines += ['theorem qualified {p g} (hit : group p = some g) : checked p g := by',
              '  unfold group at hit; split at hit']
    for p,*_ in rows:
        lines += [f'  · obtain rfl := Option.some.inj hit; exact raw{p}']
    lines += ['  · contradiction',
              'def wordAt (cs : List Chunk) (i : Nat) : Wide := match cs[i]? with',
              '  | some c => (little c.high) ++ (little c.low)',
              '  | none => 0',
              'theorem sourceWords (g : Group) (mode : g.absorb = true) (v : Nat → Wide)',
              '    (cs : List Chunk) (len : cs.length = g.n) :',
              '    regList g (right g v (wordAt cs)) = cs.map Chunk.residue := by',
              '  apply List.ext_getElem',
              '  · simp [regList,len]',
              '  · intro i _ bound',
              '    have inside : i < cs.length := by simpa using bound',
              '    simp [regList,right,mode,Residual.operand,Expr.denote,wordAt,inside,',
              "      remW,Chunk.residue,lo,hi,BitVec.extractLsb'_append_eq_left]",
              "    rw [@BitVec.setWidth_append_eq_right 64 64 (little _) (little _), @BitVec.extractLsb'_append_eq_left 64 64 (little _) (little _)]",
              'inductive RegisterStep (p : Nat) : Action → List Word → List Byte → List Word → List Byte → Prop',
              '  | hold (live tail) : RegisterStep p .hold live tail live tail',
              '  | load (live tail) (cs : List Chunk) : RegisterStep p (.load cs.length) live (cs.flatMap Chunk.bytes ++ tail)',
              '      (live ++ cs.map Chunk.residue) tail',
              '  | merge (hit : group p = some g) (mode : g.absorb = false) (v src) (tail)',
              '      (raw : outputs p v src = some result) :',
              '      RegisterStep p (.merge g.n) (regList g (left g v src) ++ regList g (right g v src)) tail result tail',
              '  | absorb (hit : group p = some g) (mode : g.absorb = true) (v) (tail) (cs : List Chunk)',
              '      (len : cs.length = g.n) (raw : outputs p v (wordAt cs) = some result) :',
              '      RegisterStep p (.absorb g.n) (regList g (left g v (wordAt cs))) (cs.flatMap Chunk.bytes ++ tail) result tail',
              'theorem projection {p a l r out rest} (step : RegisterStep p a l r out rest) : Step a l r out rest := by',
              '  cases step with',
              '  | hold => exact .hold _ _',
              '  | load => exact .load _ _ _',
              '  | merge hit _ v src tail raw =>',
              '    rw [qualified hit v src] at raw; obtain rfl := Option.some.inj raw',
              '    apply Step.merge <;> simp [regList]',
              '  | absorb hit mode v tail cs len raw =>',
              '    rw [qualified hit v (wordAt cs),sourceWords _ mode v cs len] at raw; obtain rfl := Option.some.inj raw',
              '    exact Step.absorb _ cs (by simp [regList]) len _',
              '#print axioms qualified','#print axioms projection']
    final = [r for r in enumerate(reductions(raw)) if r[1].kind=='barrett']
    lines += ['inductive Finish : Nat → Word → Word → Prop']
    for i,r in final:
        name = 'copy' if max((b for b in blocks if b.first < r.first), key=lambda b:b.first).copy else 'read'
        lines += [f'  | {name} (s : FinalState) (k : s.x 12 = foldToWord) (a : s.x 9 = reciprocal)',
                  f'      (b : s.x 8 = reductionPolynomial) (returned : finalize finish{i}Words s 8 = some x8) :',
                  f'      Finish CrcLaneImage.{name}Exit (remW (s.v 1)) x8']
    lines += ['theorem finalRegister {p last x8} (run : Finish p last x8) : x8 = last := by',
              '  cases run with']
    for i,r in final:
        name = 'copy' if max((b for b in blocks if b.first < r.first), key=lambda b:b.first).copy else 'read'
        lines += [f'  | {name} s k a b returned => exact Option.some.inj (returned.symm.trans (finish{i}Residue s k a b))']
    lines += ['#print axioms finalRegister','end CrcLaneDecode']
    return '\n'.join(lines)+'\n'
