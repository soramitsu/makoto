import DataErasedBudget

/-! From unique canonical bytes to safety and total correctness on
    the actual single-frame interpreter. The old static check runs on
    the executable suffix. The symbolic proof uses the original body,
    and the interpreter runs the original body. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def prepare (bs : List UInt8) (i fuel : Nat) :
    Option (Program × Func × Block × List Obligation) := do
  let (p,f,gs) ← generate bs i fuel
  let all ← f.body
  guard (executable p f (all.dropWhile ghost))
  return (p,f,all,gs)

variable {p : Program} {f : Func} {args : List Value}
    {gs : List Obligation} {i n fuel : Nat} {bs : List UInt8}
    {all : Block} {b : Budget}

structure Prepared (bs : List UInt8) (i fuel : Nat) (p : Program) (f : Func)
    (all : Block) (gs : List Obligation) : Prop where
  read : Raw.decodeAt (bs.length+1) bs = some p
  index : p.fns[i]? = some f
  body : f.body = some all
  made : goals p f fuel = some gs
  ok : executable p f (all.dropWhile ghost) = true

theorem prepared (ok : prepare bs i fuel = some (p,f,all,gs)) :
    Prepared bs i fuel p f all gs := by
  simp only [prepare,generate,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨_,read,_,index,_,made,rfl,rfl,rfl⟩,_,body,_,ex,rfl,rfl,rfl,rfl⟩ := ok
  exact ⟨read,index,body,made,ex⟩

variable [Meaning]

theorem safeEntry (ok : prepare bs i fuel = some (p,f,all,gs))
    (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, entryAt (bs.length+1) bs i args b n = .success out ∧
      Promises p f args out.memory out.value ∧ Ensures p i args b n out) ∨
      ∃ site tick, entryAt (bs.length+1) bs i args b n = .rejected .limit site tick := by
  have info := prepared ok
  have ready := startReady info.ok good
  let c : Config Window := ⟨Raw.start machine i all,[],0⟩
  have clean : Clean (Promises p f args) (enter p i args b n) := by
    rcases Nat.eq_zero_or_pos b.depth with zero|depth
    · simp [enter,zero,Clean]
    have same : enter p i args b n = drive machine Full.engine p f b n c (loaded f args) := by
      simp [enter,Nat.ne_of_gt depth,info.index,beginAt,info.body,ready.ready,c]
    rw [same]
    have pos : machine.rest (machine.start all) = all.takeWhile ghost ++ all.dropWhile ghost :=
      (machine.init all).trans List.takeWhile_append_dropWhile.symm
    refine safePrefix (c := c) (k := []) (tick := 0) pos List.all_takeWhile ready.shape ?_
    intro w at' m
    exact suffix (partly ready.closed ready.plain (Promises p f args) b) info.made
      (info.body.trans (congrArg some List.takeWhile_append_dropWhile.symm))
      List.all_takeWhile at' (fun g mem kind => valid g mem (by simpa [partly] using kind))
      (by simp [partly]) (suits good) pre (fun _ _ h => h)
      (fun _ _ => trivial) (fun _ _ => trivial) ready.shape rfl
      (atCode c w [] (0 + (all.takeWhile ghost).length)) rfl (ready.enters rfl rfl at')
  rw [entryRead info.read]
  cases result : enter p i args b n with
  | rejected why site tick =>
    rw [result] at clean
    exact .inr ⟨site,tick,by rw [show why = .limit from clean]⟩
  | success out =>
    rw [result] at clean
    exact .inl ⟨out,rfl,clean,ensured result⟩

def Returns (bs : List UInt8) (p : Program) (f : Func) (i : Nat)
    (all : Block) (args : List Value) : Prop :=
  ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n,
    rank b (⟨Raw.start machine i all,[],0⟩ : Config Window) < n →
      ∃ out, entryAt (bs.length+1) bs i args b n = .success out ∧
        Promises p f args out.memory out.value ∧ Ensures p i args b n out

theorem totalEntry (ok : prepare bs i fuel = some (p,f,all,gs))
    (valid : ∀ g ∈ gs, g.Valid p) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    Returns bs p f i all args := by
  have info := prepared ok
  have ready := startReady info.ok good
  let c : Config Window := ⟨Raw.start machine i all,[],0⟩
  have pos : machine.rest (machine.start all) = all.takeWhile ghost ++ all.dropWhile ghost :=
    (machine.init all).trans List.takeWhile_append_dropWhile.symm
  have done : Halts p f (Promises p f args) c (loaded f args) := by
    refine haltsPrefix (c := c) (k := []) (tick := 0) pos List.all_takeWhile ready.shape ?_
    intro w at'
    exact suffix (n := 0) (wholly ready.closed ready.plain (Promises p f args)) info.made
      (info.body.trans (congrArg some List.takeWhile_append_dropWhile.symm))
      List.all_takeWhile at' (fun g mem _ => valid g mem) (fun _ => finite)
      (suits good) pre (fun _ _ h => h) (fun _ _ => trivial) (fun _ _ => trivial)
      ready.shape rfl (atCode c w [] (0 + (all.takeWhile ghost).length)) rfl
      (ready.enters rfl rfl at')
  obtain ⟨steps,halts⟩ := done
  refine ⟨steps,fun b depth enough n time => ?_⟩
  obtain ⟨out,run,post⟩ := halts b (by simpa [c] using enough) n time
  have ran : enter p i args b n = .success out := by
    simpa [enter,Nat.ne_of_gt depth,info.index,beginAt,info.body,ready.ready,c] using run
  exact ⟨out,by rw [entryRead info.read,ran],post,ensured ran⟩

#print axioms prepared
#print axioms safeEntry
#print axioms totalEntry
end Makoto.S1.Raw.Full.Goal.Erased
