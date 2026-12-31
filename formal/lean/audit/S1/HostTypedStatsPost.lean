import HostTypedStatsScan

/-! The public precondition uses the actual first argument for an
    outward coercion. On return the same occurrence reads the exclusive
    slot, while a result coercion reads the returned value. Preserve all
    remaining clauses under the caller's choice of interpretation. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Refinements
open Schema HostLive EchoLock
open Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {a : HostBox.Request obs}
    {out : Answer Raw.Window (HostBox.Memory obs) Value} {m : Meaning}

variable {i : Nat} {ids : List Nat} {code : Raw.Block} {vs : List Value}
    {v : Value} {t : Store} {bs : List UInt8}

def Precondition (m : Meaning) (p : Schema.Program) (f : Func) (args : List Value) :=
  Goal.Within p f args ∧
  ∀ c ∈ f.requires,
    if ordinary c.prop then
      (@mean m p ⟨inputs args,inputs args,.unit,fun _ => .unit⟩ c.prop).yes
    else Counter.invariant layout 2 c.prop = true ∧
      localRead (args[0]?.getD empty) c.prop = some true

def Postcondition (m : Meaning) (p : Schema.Program) (f : Func)
    (args : List Value) (t : Store) (v : Value) :=
  ∀ c ∈ f.ensures,
    if ordinary c.prop then
      (@mean m p ⟨finals f (inputs args) t,inputs args,image v,fun _ => .unit⟩ c.prop).yes
    else
      (Counter.invariant layout 2 c.prop = true ∧ Goal.exclusive f 0 = true ∧
        StatsRefinement.Valid p 2 (Goal.slot t 0) ∧ localRead (Goal.slot t 0) c.prop = some true) ∨
      (StatsConstructor.resultOrder layout 2 c.prop = true ∧
        StatsRefinement.Valid p 2 v ∧ StatsConstructor.satisfied v c = some true)

theorem pre (good : Precondition m p f vs) : @Requires m p f vs := by
  refine ⟨good.1,?_⟩
  intro c mem
  have read := good.2 c mem
  split at read
  · exact read
  exact oldClause read.1

theorem incoming (ok : body p ids i f = true) (idx : p.fns[i]? = some f)
    (good : Static.Admissible p f vs) (needs : Precondition m p f vs)
    (c : Clause) (mem : c ∈ f.requires) (coerced : ordinary c.prop = false) :
    ∃ arg, vs[0]? = some arg ∧ Goal.exclusive f 0 = true ∧
      StatsRefinement.Valid p 2 arg ∧ localRead arg c.prop = some true := by
  have use := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 c mem
  simp only [coerced,Bool.false_or,Bool.and_eq_true] at use
  obtain ⟨decl,loan,localTy⟩ := exclusive use.1 idx
  have h := needs.2 c mem
  simp only [coerced,Bool.false_eq_true,if_false] at h
  obtain ⟨d,atZero,ty⟩ := Option.map_eq_some_iff.mp localTy
  obtain ⟨param,has,_⟩ := (Option.any_eq_true ..).mp loan
  have size : 0 < vs.length := by
    rw [good.count]
    exact (List.getElem?_eq_some_iff.mp has).choose
  have found := List.getElem?_eq_getElem size
  have typed := Static.fitsHas (good.typed _ _ _ found atZero)
  rw [ty] at typed
  rw [found,Option.getD_some] at h
  exact ⟨_,found,loan,(validRead decl use.2 typed).mp h.2,h.2⟩

theorem ordinaryPost (ok : body p ids i f = true) (job : i ∈ ids)
    (post : @Promises m p f vs t v) : Postcondition m p f vs t v := by
  intro c mem
  have use := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c mem
  have regular := (Bool.or_eq_true_iff.mp use).resolve_right fun h =>
    (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) job
  rw [if_pos regular]
  exact post c mem

theorem checkedPost (ok : body p ids a.fid f = true) (idx : p.fns[a.fid]? = some f)
    (good : Static.Admissible p f a.args) (run : HostReserve.enter p a = .success out)
    (post : @Promises m p f a.args out.memory.host.calls.live.store out.value) :
    Postcondition m p f a.args out.memory.host.calls.live.store out.value := by
  intro c mem
  split
  · exact post c mem
  rename_i special
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c mem
  have uses := (Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp hit).resolve_left special)).2
  rcases Bool.or_eq_true_iff.mp uses with loan | result
  · obtain ⟨role,shape⟩ := Bool.and_eq_true_iff.mp loan
    obtain ⟨decl,writable,_⟩ := exclusive role idx
    have valid : StatsRefinement.Valid p 2 (Goal.slot out.memory.host.calls.live.store 0) := by
      simp only [exclusiveCase,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at role
      rcases role with ⟨fid,callback⟩ | ⟨_,recorder⟩
      · exact (Record.RequestRun.callback callback fid idx good run).2.1
      exact recorded recorder idx good run post
    exact .inl ⟨shape,writable,valid,(validRead decl shape valid.1).mpr valid⟩
  obtain ⟨ready,shape⟩ := Bool.and_eq_true_iff.mp result
  obtain ⟨valid,holds⟩ := emptyStats (Bool.and_eq_true_iff.mp ready).2 idx run post
  exact .inr ⟨shape,valid,holds c mem⟩

#print axioms pre
#print axioms incoming
#print axioms ordinaryPost
#print axioms checkedPost
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Refinements
