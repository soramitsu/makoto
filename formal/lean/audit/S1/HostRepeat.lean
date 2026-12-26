import HostStep
import HostArgList

/-! Repeating a completed host statement in its resulting store. Only the
    writable argument is refreshed. The old result slot may be reused,
    and no input, window or observation tuple changes. -/
namespace Makoto.S1.HostLive
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Schema.Program} {f : Func} {s out : Raw.Full.Store} {k : StmtKind}
  {a : Site} {arg : Arg} {args : List Arg} {x : Actual} {xs : List Actual}
  {t : Host.State} {obs : Host.Observe Inputs} {w u : Effects.World} {r : Host.Reply}

theorem readStable (checks : out.tickets = s.tickets)
    (same : ∀ i ∈ mentions arg, out.locals[i]? = s.locals[i]?) :
    readArg p f out arg = readArg p f s arg := by
  apply readArgCongr checks
  · rintro i rfl
    exact same i (by simp [mentions])
  · rintro q (rfl | rfl) <;> exact same q.localId (by simp [mentions])
  · rintro j lo hi rfl
    exact ⟨same lo (by simp [mentions]),same hi (by simp [mentions])⟩

def Actual.refresh (bs : Host.Bytes) : Actual → Actual
  | .buffer j _ => .buffer j bs
  | x => x

def Site.refresh (a : Site) (bs : Host.Bytes) : Site :=
  {a with actuals := a.actuals.map (Actual.refresh bs),old := bs}

private theorem parameter (bs : Host.Bytes) (x : Actual) :
    (x.refresh bs).param = x.param := by cases x <;> rfl

private theorem layoutAfter (bs : Host.Bytes) (xs : List Actual) :
    (xs.map (Actual.refresh bs)).map Actual.param = xs.map Actual.param := by
  simp [List.map_map,Function.comp_def,parameter]

private theorem outputs (bs : Host.Bytes) (xs : List Actual) :
    (xs.map (Actual.refresh bs)).filterMap Actual.output =
      (xs.filterMap Actual.output).map (fun p => (p.1,bs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [Actual.refresh,Actual.output,ih]

private theorem selectedAfter {slot : Option Nat} {bs old : Host.Bytes}
    (ok : selectOutput xs = some (slot,old)) (len : bs.length = old.length) :
    selectOutput (xs.map (Actual.refresh bs)) = some (slot,bs) := by
  unfold selectOutput at ok ⊢
  rw [outputs]
  split at ok
  · rename_i eq
    cases ok
    have zero : bs = [] := List.length_eq_zero_iff.mp len
    rw [eq,zero]
    rfl
  · rename_i j before eq
    cases ok
    rw [eq]
    rfl
  · contradiction

private theorem bufferSlot {j : Nat} {bs : Host.Bytes} (sel : selectOutput a.actuals = some (a.slot,a.old))
    (member : Actual.buffer j bs ∈ a.actuals) : a.slot = some j ∧ a.old = bs := by
  have inside : (j,bs) ∈ a.actuals.filterMap Actual.output :=
    List.mem_filterMap.mpr ⟨_,member,rfl⟩
  unfold selectOutput at sel
  split at sel
  · rename_i eq
    rw [eq] at inside
    contradiction
  · rename_i k before eq
    rw [eq] at inside
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp inside)
    exact Prod.mk.inj (Option.some.inj sel.symm)
  · contradiction

/-- A result write cannot affect a scalar or a shared view. Neither its
    source nor the coordinates of any range can be overwritten. -/
theorem inputAfter (ready : Ready p f s k (readArg p f s) a)
    (wrote : Written s a.dst a.slot a.old t out)
    (call : k = .Call (some a.dst) (.Fn a.callee) args []) (used : arg ∈ args)
    (got : readArg p f s arg = some x) (input : x.output = none) :
    readArg p f out arg = some x := by
  obtain ⟨other,eq,_,indep⟩ := ready.arguments
  rw [call] at eq
  cases eq
  have avoids : a.dst ∉ args.flatMap mentions := by
    simp only [independent,Bool.and_eq_true,Bool.not_eq_true'] at indep
    simpa using indep.1
  rw [← got]
  apply readStable wrote.tickets
  intro i inside
  apply wrote.other
  · intro same
    subst i
    exact avoids (List.mem_flatMap.mpr ⟨arg,used,inside⟩)
  · intro slot
    have same := ready.outputMention slot call used inside
    subst arg
    simp only [readArg,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at got
    obtain ⟨_,_,_,_,rfl⟩ := got
    contradiction

private theorem updateList {before after : Arg → Option Actual} {bs : Host.Bytes}
    (ok : args.mapM before = some xs)
    (one : ∀ arg ∈ args, ∀ x ∈ xs, before arg = some x → after arg = some (x.refresh bs)) :
    args.mapM after = some (xs.map (Actual.refresh bs)) := by
  induction args generalizing xs with
  | nil => simp at ok; subst xs; rfl
  | cons y ys ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨z,first,zs,rest,rfl⟩ := ok
    have start := one y (by simp) z (by simp) first
    have tail := ih rest fun arg hm x hx => one arg (.tail _ hm) x (.tail _ hx)
    rw [List.mapM_cons,start,tail]
    rfl

theorem argumentsAfter (ready : Ready p f s k (readArg p f s) a)
    (wrote : Written s a.dst a.slot a.old t out)
    (call : k = .Call (some a.dst) (.Fn a.callee) args []) :
    args.mapM (readArg p f out) = some (a.actuals.map (Actual.refresh t.buf)) := by
  obtain ⟨other,eq,passed,_⟩ := ready.arguments
  rw [call] at eq
  cases eq
  apply updateList passed
  intro arg used x member got
  cases x with
  | scalar | shared => exact inputAfter ready wrote call used got rfl
  | buffer j bs =>
    have slot := (bufferSlot ready.output member).1
    rw [(readBuffer got).1]
    exact readWhole (bufferAfter ready wrote slot) p

private theorem scalarSame (bs : Host.Bytes) (xs : List Actual) (ty : IntTy) (i : Nat) :
    scalarAt (xs.map (Actual.refresh bs)) ty i = scalarAt xs ty i := by
  unfold scalarAt
  rw [List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some v => cases v <;> rfl

private theorem sharedSame (bs : Host.Bytes) (xs : List Actual) (i : Nat) :
    sharedAt (xs.map (Actual.refresh bs)) i = sharedAt xs i := by
  unfold sharedAt
  rw [List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some v => cases v <;> rfl

private theorem wordSame (bs : Host.Bytes) (xs : List Actual) :
    wordAt (xs.map (Actual.refresh bs)) = wordAt xs := by
  funext i
  simp [wordAt,scalarSame]

private theorem inputSame (bs : Host.Bytes) (xs : List Actual) :
    Source.read (xs.map (Actual.refresh bs)) = Source.read xs := by
  funext source
  cases source <;> simp [Source.read,scalarSame,sharedSame,wordSame]

theorem Site.refreshCall (a : Site) (bs : Host.Bytes) : (a.refresh bs).call = a.call := by
  simp [Site.refresh,Site.call,request,start,count,inputs,wordSame,inputSame]

private theorem tag {g : Func} (ok : prepare p f s k = some a)
    (call : k = .Call (some a.dst) (.Fn a.callee) args []) (fn : p.fns[a.callee]? = some g) :
    HostDispatch.metadata g = some a.op := by
  simp only [prepare,call,inspect,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨op,identified,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := ok
  exact (congrArg Site.op eq) ▸ identified

/-- The same call statement can be prepared again in the returned store.
    The output buffer, if present, now contains the bytes just written. -/
theorem prepareAfter (ok : prepare p f s k = some a)
    (wrote : Written s a.dst a.slot a.old t out) :
    prepare p f out k = some (a.refresh t.buf) := by
  have ready := prepared ok
  obtain ⟨args,call,_,disjoint⟩ := ready.arguments
  obtain ⟨g,index,decl,eff⟩ := ready.signature
  have allowed : (g.effects.all fun e => f.effects.contains e) = true := by
    simpa [List.all_eq_true] using eff
  have clean : clear out a.dst a.slot = true := by
    unfold clear
    rw [wrote.tickets]
    exact ready.tickets
  have identified := tag ok call index
  have argsOk := argumentsAfter ready wrote call
  have dest := ready.destination
  have available := availableAfter wrote
  have output := selectedAfter ready.output wrote.bufferLength
  have layout := ready.layout
  simp only [prepare,call,inspect,index,identified,decl,allowed,dest,available,argsOk,layoutAfter,layout,output,
    disjoint,clean,Site.refresh,Option.bind_eq_bind,Option.bind_some]
  simp [guard]

theorem reprepare (ok : prepare p f s k = some a)
    (ran : step p f k obs s w r = some (out,u)) :
    prepare p f out k = some (a.refresh (Host.applyReply a.call a.initial r).buf) :=
  prepareAfter ok (safe ok ran).store

#print axioms readStable
#print axioms inputAfter
#print axioms argumentsAfter
#print axioms Site.refreshCall
#print axioms prepareAfter
#print axioms reprepare
end Makoto.S1.HostLive
