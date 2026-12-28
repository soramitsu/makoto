import HostSite
import HostOperands

/-! Correspondence of the checked host argument list with the arguments of
    the statement. The selected output has exactly one occurrence among
    all argument roots, copies and indices. -/
namespace Makoto.S1.HostLive
open Schema
set_option autoImplicit false

variable {p : Schema.Program} {f : Func} {s : Raw.Full.Store} {k : StmtKind} {site : Site}
variable {i j : Nat} {x : Actual} {args : List Arg} {xs : List Actual} {bs : Host.Bytes}

/-- What each positional value means in the caller's store. -/
def Actual.Origin (p : Schema.Program) (f : Func) (s : Raw.Full.Store) (a : Arg) : Actual → Prop
  | .scalar t z =>
    Raw.Data.inRange t z = true ∧ ∃ o, a = .Value o ∧
      Raw.Full.readOperand s o = some (Raw.Full.number z t,s) ∧
      (o = .Const (.Int (toString z) t) ∨ ∃ j, o = .Copy j ∧ IntegerLocal f s j t z)
  | .shared bytes =>
    (∃ q, a = .Shared q ∧ Raw.Full.view s q true = some (encode bytes) ∧ RangeSource f s q bytes) ∨
    ∃ j, a = .Const j ∧ Raw.Full.Constant.bytes p j = some (bytes.map Fin.val)
  | .buffer j bytes => a = .Mut ⟨j,[]⟩ ∧ ByteLocal f s j bytes

private theorem origin {a : Arg} (ok : readArg p f s a = some x) : x.Origin p f s a := by
  cases x with
  | scalar => exact readScalar ok
  | shared => exact readShared ok
  | buffer => exact readBufferLocal ok

private theorem positions (ok : args.mapM (readArg p f s) = some xs) :
    args.length = xs.length ∧
    ∀ (i : Nat) (x : Actual), xs[i]? = some x → ∃ a, args[i]? = some a ∧ x.Origin p f s a := by
  induction args generalizing xs with
  | nil =>
    simp at ok
    subst xs
    simp
  | cons a args ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨y,first,ys,rest,rfl⟩ := ok
    obtain ⟨same,next⟩ := ih rest
    refine ⟨by simp [same],?_⟩
    intro i x found
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at found
      subst x
      exact ⟨a,rfl,origin first⟩
    | succ i => exact next i x found

theorem Ready.positional (ready : Ready p f s k (readArg p f s) site) :
    ∃ args, k = .Call (some site.dst) (.Fn site.callee) args [] ∧
      args.length = site.actuals.length ∧
      ∀ (i : Nat) (x : Actual), site.actuals[i]? = some x → ∃ a, args[i]? = some a ∧ x.Origin p f s a := by
  obtain ⟨args,call,ok,_⟩ := ready.arguments
  exact ⟨args,call,positions ok⟩

theorem Ready.position (ready : Ready p f s k (readArg p f s) site)
    (slot : site.actuals[i]? = some x) :
    ∃ args a, k = .Call (some site.dst) (.Fn site.callee) args [] ∧
      args[i]? = some a ∧ x.Origin p f s a := by
  obtain ⟨args,call,_,atIndex⟩ := ready.positional
  obtain ⟨a,here,source⟩ := atIndex i x slot
  exact ⟨args,a,call,here,source⟩

theorem Ready.scalarValid {t : IntTy} {z : Int} (ready : Ready p f s k (readArg p f s) site)
    (slot : site.actuals[i]? = some (.scalar t z)) : Raw.Data.inRange t z = true := by
  obtain ⟨_,_,_,_,source⟩ := ready.position slot
  exact source.1

theorem Ready.sharedOrigin (ready : Ready p f s k (readArg p f s) site)
    (slot : site.actuals[i]? = some (.shared bs)) :
    ∃ args, k = .Call (some site.dst) (.Fn site.callee) args [] ∧
      ((∃ q, args[i]? = some (.Shared q) ∧ Raw.Full.view s q true = some (encode bs) ∧
        RangeSource f s q bs) ∨
       (∃ n, args[i]? = some (.Const n) ∧ Raw.Full.Constant.bytes p n = some (bs.map Fin.val))) := by
  obtain ⟨args,a,call,here,source⟩ := ready.position slot
  refine ⟨args,call,?_⟩
  rcases source with ⟨q,rfl,view,bounds⟩ | ⟨n,rfl,decl⟩
  · exact .inl ⟨q,here,view,bounds⟩
  · exact .inr ⟨n,here,decl⟩

theorem Ready.bufferOrigin (ready : Ready p f s k (readArg p f s) site)
    (slot : site.actuals[i]? = some (.buffer j bs)) :
    ∃ args, k = .Call (some site.dst) (.Fn site.callee) args [] ∧
      args[i]? = some (.Mut ⟨j,[]⟩) ∧ ByteLocal f s j bs := by
  obtain ⟨args,a,call,here,source⟩ := ready.position slot
  obtain ⟨rfl,decl⟩ := source
  exact ⟨args,call,here,decl⟩

/-- Split at the only occurrence of the writable buffer. No argument on
    either side names its local, including through a range endpoint. -/
theorem Ready.outputSplit (ready : Ready p f s k (readArg p f s) site)
    (out : site.slot = some j) :
    ∃ before after, k = .Call (some site.dst) (.Fn site.callee)
      (before ++ .Mut ⟨j,[]⟩ :: after) [] ∧
      j ∉ before.flatMap mentions ∧ j ∉ after.flatMap mentions := by
  obtain ⟨args,call,passed,disjoint⟩ := ready.arguments
  have output := ready.output
  rw [out] at output disjoint
  have src : Sources s (readArg p f s) := fun ok => readBuffer ok
  obtain ⟨before,after,rfl⟩ := List.append_of_mem (selected src passed output).1
  refine ⟨before,after,call,?_⟩
  simp only [independent,Bool.and_eq_true,beq_iff_eq] at disjoint
  have count := disjoint.2.2
  rw [List.flatMap_append,List.flatMap_cons,List.count_append,List.count_append] at count
  have once : (mentions (.Mut ⟨j,[]⟩)).count j = 1 := by simp [mentions]
  rw [once] at count
  exact ⟨List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩

theorem Ready.outputMention (ready : Ready p f s k (readArg p f s) site)
    (out : site.slot = some j) (call : k = .Call (some site.dst) (.Fn site.callee) args [])
    {a : Arg} (member : a ∈ args) (used : j ∈ mentions a) : a = .Mut ⟨j,[]⟩ := by
  obtain ⟨before,after,split,earlier,later⟩ := ready.outputSplit out
  rw [call] at split
  cases split
  rcases List.mem_append.mp member with before | rest
  · exact False.elim (earlier (List.mem_flatMap.mpr ⟨a,before,used⟩))
  rcases List.mem_cons.mp rest with same | after
  · exact same
  · exact False.elim (later (List.mem_flatMap.mpr ⟨a,after,used⟩))

/-- Every shared or scalar input retains its original position and avoids
    the output local, also when the local might serve as a range bound. -/
theorem Ready.inputSeparate (ready : Ready p f s k (readArg p f s) site)
    (slot : site.actuals[i]? = some x) (input : x.output = none) (out : site.slot = some j) :
    ∃ args a, k = .Call (some site.dst) (.Fn site.callee) args [] ∧
      args[i]? = some a ∧ x.Origin p f s a ∧ j ∉ mentions a := by
  obtain ⟨args,a,call,here,source⟩ := ready.position slot
  refine ⟨args,a,call,here,source,?_⟩
  intro used
  have eq := ready.outputMention out call (List.mem_of_getElem? here) used
  subst a
  cases x <;> simp [Actual.output,Actual.Origin] at input source

#print axioms Ready.positional
#print axioms Ready.scalarValid
#print axioms Ready.sharedOrigin
#print axioms Ready.bufferOrigin
#print axioms Ready.outputSplit
#print axioms Ready.outputMention
#print axioms Ready.inputSeparate
end Makoto.S1.HostLive
