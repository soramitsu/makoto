import MultiFrameSyntax
import GridDecode
import ForestDecode

/-! Check both snapshot pairs on both loops. Require the computed
base to use both decremented counters and every endpoint to use
that base. The allocator still copies x from the original slot. -/
namespace Makoto.S1.MultiFrame
open Windows
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def view (old : Bool) (ns : List Nat) : Schema.Spec → Option Nat
  | ⟨.Local r,.Array (.Int .U8) n,_⟩ => do
    guard (!old && ns[r]? == some n)
    return r
  | ⟨.Old ⟨.Local r,.Array (.Int .U8) m,_⟩,.Array (.Int .U8) n,_⟩ => do
    guard (old && ns[r]? == some n && m == n)
    return r
  | _ => none

private def cell (old : Bool) (ns : List Nat) : Schema.Spec → Option (Nat × Nat)
  | ⟨.SeqIndex ⟨.View root,.Seq (.Int .U8),_⟩
      ⟨.Binary .Add ⟨.Lift ⟨.Local 3,.Int .Usize,_⟩,.MathInt,_⟩
        ⟨.Int offset,.MathInt,_⟩,.MathInt,_⟩,.Int .U8,_⟩ => do
    return (← view old ns root,← Owned.decimal false offset)
  | _ => none

private def test (ns : List Nat) : Schema.Clause → Option ((Nat × Nat) × Nat)
  | ⟨⟨.Binary .Lt ⟨.Lift s,.MathInt,_⟩ ⟨.Int t,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ => do
    return (← cell false ns s,← Owned.decimal false t)
  | _ => none

private def frame (ns : List Nat) (r o : Nat) : Schema.Clause → Option Unit
  | ⟨⟨.Binary .Eq cur old,.Bool,_⟩,.Inline,_⟩ => do
    guard ((← cell false ns cur) == (r,o) && (← cell true ns old) == (r,o))
  | _ => none

private def loop (ns : List Nat) (l r dst site : Nat) :
    List Schema.Stmt → Option (Nat × List Schema.Stmt)
  | [init,⟨.While head cond [lim,a,b] measure body false,j,sp⟩] => do
    frame ns 0 l a
    frame ns 2 r b
    Grid.readLoop 5 dst site [init,⟨.While head cond [lim] measure body false,j,sp⟩]
  | _ => none

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] && fill.decreases.isEmpty)
  guard (fill.params.length == 6 && fill.params.zipIdx.all fun
    | (⟨i,.RefMut⟩,j) => i == j && i < 3
    | (⟨i,.Value⟩,j) => i == j && i ≥ 3
    | _ => false)
  let [n0,n1,n2] ← (fill.locals.take 3).zipIdx.mapM Grid.root | none
  let ns := [n0,n1,n2]
  let ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
      ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "n0" 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp 0,.Bool,false,false,_⟩ :: ⟨.Temp 1,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "n1" 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp 2,.Bool,false,false,_⟩ :: ⟨.Temp 3,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "offset" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "idx" 0,.Int .Usize,false,false,_⟩ :: arm := fill.locals.drop 3 | none
  guard (Grid.armLocals 4 0 arm)
  let [u,v,t,t'] := fill.requires | none
  let [w,w'] := fill.ensures | none
  let ((0,left),pre) ← test ns t | none
  let ((2,right),pre') ← test ns t' | none
  let (out,post) ← test ns w
  let (other,post') ← test ns w'
  guard (out == (0,left) && other == (2,right))
  let [init,outer,⟨.Return none,24,_⟩] ← fill.body | none
  let (cap,rest) ← loop ns left right 6 0 [init,outer]
  let (cap',inner) ← loop ns left right 9 5 rest
  let [⟨.Let 12 (.Binary .Add (.Copy 3) (.Copy 6)),10,_⟩,
       ⟨.Let 13 (.Binary .Add (.Copy 12) (.Copy 9)),11,_⟩,
       ⟨.Call (some 14) (.Fn 8) [.Value (.Copy 4)] [],12,_⟩,
       ⟨.Switch (.Move 14) [⟨.Bind 1 [some 15],yes⟩,⟨.None,[]⟩],13,_⟩] := inner | none
  let ⟨⟨0,a,b⟩,⟨1,c,d⟩,⟨2,e,f⟩⟩ ← Forest.readSite 3 13 14 12 yes | none
  return ⟨n0,n1,n2,← Multi.upper 3 [u],← Multi.upper 5 [v],cap,cap',
    a,b,c,d,e,f,left,right,pre,pre',post,post'⟩

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7 && p.fns.length == 9)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Chain.signature (← p.fns[5]?) &&
    Bridge.unitEntry (← p.fns[7]?) && Cross.allocator (← p.fns[8]?))
  caller (← p.fns[6]?)

private def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ Connected p q ∧ Chain.putBody ((p.fns[5]?).bind (·.body)) = true

private instance (p : Schema.Program) (q : Shape) : Decidable (Checked p q) := by
  unfold Checked Connected
  infer_instance

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if Checked p q then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

private theorem checked {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    Checked p q := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · cases ok
    assumption
  contradiction

theorem helper_body {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    Chain.putBody ((p.fns[5]?).bind (·.body)) = true := (checked h).2.2

theorem projected {bytes : CoreBytes.Bytes} {q : Shape}
    (source : CoreBytes.Projected bytes decode q) :
    q.Bounded ∧ ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      interpret p = some q ∧ Connected p q := by
  obtain ⟨depth,j,raw,seen⟩ := source
  obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp seen
  exact ⟨(checked h).1,p,⟨depth,j,raw,read⟩,h,(checked h).2.1⟩

-- Recover both actual read operands, including the local, element
-- type, offset literal and the presence of Old on only one side.
def ReadAt (old : Bool) (ns : List Nat) (r o : Nat) (s : Schema.Spec) :=
  ∃ root v a b c d e f,
    s = ⟨.SeqIndex ⟨.View root,.Seq (.Int .U8),a⟩
      ⟨.Binary .Add ⟨.Lift ⟨.Local 3,.Int .Usize,b⟩,.MathInt,c⟩
        ⟨.Int v,.MathInt,d⟩,.MathInt,e⟩,.Int .U8,f⟩ ∧
    Owned.decimal false v = some o ∧
    ∃ n a, ns[r]? = some n ∧
      if old then ∃ b, root = ⟨.Old ⟨.Local r,.Array (.Int .U8) n,b⟩,.Array (.Int .U8) n,a⟩
      else root = ⟨.Local r,.Array (.Int .U8) n,a⟩

private theorem read_at {old : Bool} {ns : List Nat} {r o : Nat} {s : Schema.Spec}
    (h : cell old ns s = some (r,o)) : ReadAt old ns r o s := by
  unfold cell at h
  split at h
  · simp only [Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨u,root,v,offset,ok⟩ := h
    cases ok
    refine ⟨_,_,_,_,_,_,_,_,rfl,offset,?_⟩
    unfold view at root
    split at root
    · obtain ⟨_,guarded,value⟩ := Option.bind_eq_some_iff.mp root
      cases value
      unfold guard at guarded
      split at guarded
      · rename_i flag
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at flag
        rw [flag.1]
        exact ⟨_,_,flag.2,rfl⟩
      contradiction
    · obtain ⟨_,guarded,value⟩ := Option.bind_eq_some_iff.mp root
      cases value
      unfold guard at guarded
      split at guarded
      · rename_i flag
        simp only [Bool.and_eq_true,beq_iff_eq] at flag
        rw [flag.1.1]
        obtain ⟨⟨_,n⟩,rfl⟩ := flag
        exact ⟨_,_,n,_,rfl⟩
      contradiction
    contradiction
  contradiction

def Pair (ns : List Nat) (r o : Nat) (cl : Schema.Clause) :=
  ∃ cur old a b, cl = ⟨⟨.Binary .Eq cur old,.Bool,a⟩,.Inline,b⟩ ∧
    ReadAt false ns r o cur ∧ ReadAt true ns r o old

private theorem pair_of_frame {ns : List Nat} {r o : Nat} {cl : Schema.Clause} {out : Unit}
    (h : frame ns r o cl = some out) : Pair ns r o cl := by
  unfold frame at h
  split at h
  · simp only [Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,before,y,after,ok⟩ := h
    have both : x = (r,o) ∧ y = (r,o) := by simpa [guard] using ok
    exact ⟨_,_,_,_,rfl,read_at (before.trans (congrArg some both.1)),
      read_at (after.trans (congrArg some both.2))⟩
  contradiction

def Cut (q : Shape) (dst site cap : Nat) (stmts rest : List Schema.Stmt) :=
  ∃ init head cond lim a b measure body j sp,
    stmts = [init,⟨.While head cond [lim,a,b] measure body false,j,sp⟩] ∧
    Pair q.sizes 0 q.left a ∧ Pair q.sizes 2 q.right b ∧
    Grid.readLoop 5 dst site [init,⟨.While head cond [lim] measure body false,j,sp⟩] =
      some (cap,rest)

private theorem cut_of_loop {q : Shape} {dst site cap : Nat} {xs rest : List Schema.Stmt}
    (h : loop q.sizes q.left q.right dst site xs = some (cap,rest)) :
    Cut q dst site cap xs rest := by
  unfold loop at h
  split at h
  · simp only [Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,l,_,r,scan⟩ := h
    exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,pair_of_frame l,pair_of_frame r,scan⟩
  contradiction

def Snapshot (q : Shape) (fill : Schema.Func) :=
  ∃ init outer span rest a b c d yes,
    fill.body = some [init,outer,⟨.Return none,24,span⟩] ∧
    Cut q 6 0 q.u [init,outer] rest ∧
    Cut q 9 5 q.v rest [⟨.Let 12 (.Binary .Add (.Copy 3) (.Copy 6)),10,a⟩,
      ⟨.Let 13 (.Binary .Add (.Copy 12) (.Copy 9)),11,b⟩,
      ⟨.Call (some 14) (.Fn 8) [.Value (.Copy 4)] [],12,c⟩,
      ⟨.Switch (.Move 14) [⟨.Bind 1 [some 15],yes⟩,⟨.None,[]⟩],13,d⟩] ∧
    Forest.readSite 3 13 14 12 yes = some q.call ∧
    ∃ u v t t' w w', fill.requires = [u,v,t,t'] ∧ fill.ensures = [w,w'] ∧
    Multi.upper 3 [u] = some q.l ∧ Multi.upper 5 [v] = some q.m ∧
    test q.sizes t = some ((0,q.left),q.pre) ∧ test q.sizes t' = some ((2,q.right),q.pre') ∧
    test q.sizes w = some ((0,q.left),q.post) ∧ test q.sizes w' = some ((2,q.right),q.post')

theorem snapshot_flow {p : Schema.Program} {q : Shape} (seen : interpret p = some q) :
    ∃ fill, p.fns[6]? = some fill ∧ Snapshot q fill := by
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp seen
  split at ok
  · cases ok
    unfold inspect at read
    simp only [Bind.bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,fill,site,seen⟩ := read
    unfold caller at seen
    simp only [Bind.bind,Option.bind_eq_some_iff] at seen
    obtain ⟨_,_,_,_,_,_,r⟩ := seen
    split at r
    · split at r
      · simp only [Option.bind_eq_some_iff] at r
        obtain ⟨_,_,req⟩ := r
        split at req
        · rename_i requiresEq
          split at req
          · rename_i ensuresEq
            simp only [Option.bind_eq_some_iff] at req
            obtain ⟨_,inL,go⟩ := req
            split at go
            · simp only [Option.bind_eq_some_iff] at go
              obtain ⟨_,inR,go⟩ := go
              split at go
              · simp only [Option.bind_eq_some_iff] at go
                obtain ⟨⟨_,_⟩,outL,⟨_,_⟩,outR,_,same,_,body,rest⟩ := go
                simp only [guard,Bool.and_eq_true,beq_iff_eq] at same
                split at same
                · rename_i tests
                  obtain ⟨rfl,rfl⟩ := tests
                  split at rest
                  · simp only [Option.bind_eq_some_iff] at rest
                    obtain ⟨⟨_,_⟩,first,⟨_,inner⟩,second,tail⟩ := rest
                    split at tail
                    · rename_i h
                      dsimp only at h
                      subst inner
                      obtain ⟨_,siteOk,finish⟩ := Option.bind_eq_some_iff.mp tail
                      split at finish
                      · simp only [Option.bind_eq_some_iff] at finish
                        obtain ⟨_,lim,_,steps,done⟩ := finish
                        cases done
                        refine ⟨fill,site,_,_,_,_,_,_,_,_,_,body,cut_of_loop first,
                          cut_of_loop second,siteOk,_,_,_,_,_,_,
                          requiresEq,ensuresEq,lim,steps,inL,inR,outL,outR⟩
                      contradiction
                    contradiction
                  contradiction
                contradiction
              contradiction
            contradiction
          contradiction
        contradiction
      contradiction
    contradiction
  contradiction

end Makoto.S1.MultiFrame
