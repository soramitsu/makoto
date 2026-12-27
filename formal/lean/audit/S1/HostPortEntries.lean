import HostPortRows

/-! Nullary caller signatures and the result type at a successful entry.
    Ordinary steps preserve the bottom activation. A host reply changes
    its active store but keeps the identity of the entry function. -/
namespace Makoto.S1.HostLive.StaticFlow.PortRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i : Nat} {f : Func} {ret : IntTy}
  {obs : Machine.Obs} {n : Nat} {b : Raw.Budget} {c : Raw.Config Window}
  {s : Machine.Memory obs} {d : Machine.Change obs}
  {out : Full.Answer Window (Machine.Memory obs) Full.Value}

def nullary (p : Schema.Program) (i : Nat) (ret : IntTy) : Bool :=
  p.fns[i]?.any fun f => f.params.isEmpty && f.requires.isEmpty && decide (f.ret = .Int ret)

theorem entry [Meaning] (ok : nullary p i ret = true) (idx : p.fns[i]? = some f) :
    Static.Admissible p f [] ∧ Goal.Requires p f [] ∧ f.ret = .Int ret := by
  simp only [nullary,idx,Option.any_some,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨params,pre⟩,result⟩ := ok
  refine ⟨⟨by simp [params],?_,by simp,by simp⟩,?_,result⟩
  · simp
  · simp [Requires,Within,pre]

def root (m : Calls.State) : Option Nat := m.bottom.map Prod.fst

private theorem put (m : Calls.State) (t : Store) : root (Machine.put m t) = root m := by
  cases split : m.saved <;>
    simp only [root,Machine.put,Calls.State.bottom,Calls.State.tags,Calls.State.acts,split,
      List.map_cons,List.map_nil,List.getLast?_cons_cons,List.getLast?_singleton,Option.map_some]
  rfl

private theorem performed {k : StmtKind} (ok : Machine.perform p s k = .ok d) :
    root d.data.calls = root s.calls := by
  unfold Machine.perform at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact put _ _
  · cases localStep : Calls.perform p s.calls k <;> rw [localStep] at ok <;> try contradiction
    cases ok
    exact congrArg (Option.map Prod.fst) (Calls.keepsBottom localStep).1

private theorem branched {cond : Schema.Operand}
    (ok : Machine.ordinary s (Calls.branch s.calls cond) = .ok d) :
    root d.data.calls = root s.calls := by
  cases localStep : Calls.branch s.calls cond <;> rw [localStep] at ok <;> try contradiction
  simp only [Calls.branch,bindOk,reqOk,pureOk] at localStep
  obtain ⟨_,_,_,_,rfl⟩ := localStep
  cases ok
  exact put _ _

private theorem effect {stack : Raw.Spine Window}
    (ok : effectAt machine (Machine.engine obs) p f s stack = .ok d) :
    root d.data.calls = root s.calls := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact performed ok
    · cases ok; rfl
  · exact branched ok
  · cases ok; rfl

theorem rootPreserved (run : drive machine (Machine.engine obs) p f b n c s = .success out) :
    root out.memory.calls = root s.calls ∧ Calls.finish p out.memory.calls out.value = true := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at run
    dsimp only at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    rename_i d step
    have here := effect step
    split at run <;> try contradiction
    split at run <;> try contradiction
    · cases rest : drive machine (Machine.engine obs) p f b n (Raw.step machine p b d.advice c).state d.data with
      | rejected => rw [rest] at run; contradiction
      | success q =>
        rw [rest] at run
        cases run
        exact ⟨(ih rest).1.trans here,(ih rest).2⟩
    · split at run <;> try contradiction
      rename_i ends
      cases run
      exact ⟨here,ends⟩

variable {input : Calls.Oracle} {w : Effects.World} {t : Store} {tape : Machine.Tape obs}
  {post : Machine.VC.Contract} {limit : Bool}

theorem returned (idx : p.fns[i]? = some f)
    (run : drive machine (Machine.engine obs) p f b n c
      ⟨Calls.boot f i t b input,w,tape⟩ = .success out) :
    Static.Has p false f.ret out.value := by
  obtain ⟨same,finish⟩ := rootPreserved run
  change root out.memory.calls = some i at same
  have alone : out.memory.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [root,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq] at same
  have fn : p.fns[out.memory.calls.live.fid]? = some f := by rw [same,idx]
  simp only [Calls.finish,fn,Bool.and_eq_true] at finish
  exact Static.fitsHas finish.2.1

def integer (ret : IntTy) (v : Full.Value) : Prop :=
  ∃ z : Int, v = number z ret ∧ Data.inRange ret z = true

theorem integerResult (ok : nullary p i ret = true)
    (sat : Machine.VC.satisfies p i [] input obs w b n limit post) :
    Machine.VC.satisfies p i [] input obs w b n limit
      (fun q g c m u v => post q g c m u v ∧ integer ret v) := by
  obtain ⟨depth,g,z,store,idx,start,prep,runs⟩ := sat
  simp only [nullary,idx,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨depth,g,z,store,idx,start,prep,fun rs => ?_⟩
  specialize runs rs
  dsimp only at runs ⊢
  split at runs
  · exact runs
  · rename_i out ran
    have value := returned idx ran
    rw [ok.2] at value
    exact ⟨runs.1,runs.2,Static.isNumber value⟩

def entries (p : Schema.Program) :=
  verify p && nullary p 8 .U16 && nullary p 9 .U64

def entriesBytes (bs : List UInt8) := (WindowRows.decode bs).any entries

theorem entriesChecked {bs : List UInt8} (ok : entriesBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p ∧
      nullary p 8 .U16 = true ∧ nullary p 9 .U64 = true := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨both,limit⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨rows,listen⟩ := Bool.and_eq_true_iff.mp both
  have accepted : verifyBytes bs = true := (Option.any_eq_true ..).mpr ⟨p,read,rows⟩
  obtain ⟨q,decoded,repr,bundle⟩ := checked accepted
  have eq : WindowRows.decode bs = some q := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using decoded
  rw [read] at eq
  cases eq
  exact ⟨p,decoded,repr,bundle,listen,limit⟩

#print axioms entriesChecked
#print axioms entry
#print axioms returned
#print axioms integerResult

end Makoto.S1.HostLive.StaticFlow.PortRows
