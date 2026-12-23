import FrameLoopSyntax
import GridDecode
import ForestDecode

/-! Require the same immutable index and root in the precondition,
in both sides of the invariant and in the postcondition. Only the
right side of the invariant may refer to the old array. -/
namespace Makoto.S1.FrameLoop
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
      arm := fill.locals.drop 3 | none
  guard (Grid.armLocals 2 0 arm)
  let [u,v,t] := fill.requires | none
  let [w] := fill.ensures | none
  let (watch,pre) ← test ns t
  let (out,post) ← test ns w
  guard ((watch.1 == 0 || watch.1 == 2) && watch == out)
  let [init,⟨.While head cond [lim,⟨⟨.Binary .Eq cur old,.Bool,_⟩,.Inline,_⟩]
      measure body false,site,sp⟩,⟨.Return none,17,_⟩] ← fill.body | none
  guard ((← cell false ns cur) == watch && (← cell true ns old) == watch)
  let (cap,rest) ← Grid.readLoop 5 6 0 [init,⟨.While head cond [lim] measure body false,site,sp⟩]
  let [⟨.Call (some 9) (.Fn 8) [.Value (.Copy 4)] [],5,_⟩,
       ⟨.Switch (.Move 9) [⟨.Bind 1 [some 10],yes⟩,⟨.None,[]⟩],6,_⟩] := rest | none
  let ⟨⟨0,a,b⟩,⟨1,c,d⟩,⟨2,e,f⟩⟩ ← Forest.readSite 3 3 9 5 yes | none
  return ⟨n0,n1,n2,← Multi.upper 3 [u],← Multi.upper 5 [v],cap,
    a,b,c,d,e,f,watch.1 == 2,watch.2,pre,post⟩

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

def Snapshot (q : Shape) (fill : Schema.Func) :=
  ∃ init head cond lim cur old a b measure body site sp span,
    fill.body = some [init,⟨.While head cond [lim,⟨⟨.Binary .Eq cur old,.Bool,a⟩,.Inline,b⟩]
      measure body false,site,sp⟩,⟨.Return none,17,span⟩] ∧
    ReadAt false q.sizes q.root q.offset cur ∧ ReadAt true q.sizes q.root q.offset old ∧
    ∃ u v t w, fill.requires = [u,v,t] ∧ fill.ensures = [w] ∧
    test q.sizes t = some ((q.root,q.offset),q.pre) ∧
    test q.sizes w = some ((q.root,q.offset),q.post)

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
            obtain ⟨⟨⟨j,o⟩,pre⟩,testIn,⟨out,post⟩,testOut,_,same,_,body,rest⟩ := req
            have eq : (j = 0 ∨ j = 2) ∧ (j,o) = out := by simpa [guard] using same
            obtain ⟨roots,rfl⟩ := eq
            split at rest
            · simp only [Option.bind_eq_some_iff] at rest
              obtain ⟨first,now,second,before,_,both,_,_,cont⟩ := rest
              have bothEq : first = (j,o) ∧ second = (j,o) := by simpa [guard] using both
              obtain ⟨rfl,rfl⟩ := bothEq
              split at cont
              · obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp cont
                split at next
                · simp only [Option.bind_eq_some_iff] at next
                  obtain ⟨_,_,_,_,finished⟩ := next
                  cases finished
                  rcases roots with rfl | rfl <;> exact
                    ⟨fill,site,_,_,_,_,_,_,_,_,_,_,_,_,_,body,
                      read_at now,read_at before,_,_,_,_,requiresEq,ensuresEq,testIn,testOut⟩
                contradiction
              contradiction
            contradiction
          contradiction
        contradiction
      contradiction
    contradiction
  contradiction

end Makoto.S1.FrameLoop
