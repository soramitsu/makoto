import HostTypedHostLocal

/-! Decide the exact locality condition for the live host, box and
    reservation engines. Locality quantifies over every memory and
    instruction, including instructions not present in an entry's body.
    A scheduler clock declaration can matter only if some caller has
    both the time effect and a writable signed result temporary. -/
namespace Makoto.S1.Cooperative.Network.Typed
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {f g : Func} {op : HostOp} {i j dst : Nat}
    {obs : Machine.Obs} {oracle : HostBox.Oracle}

private def service (g : Func) : Bool :=
  match g.intrinsic with
  | some (.Host op) => timer op && HostSignatures.accepts op g
  | _ => false

private def caller (f : Func) : Bool :=
  f.effects.contains .Time && (List.range f.locals.length).any (resultSlot f)

def noTimers (p : Schema.Program) : Bool :=
  !(p.fns.any service && p.fns.any caller)

private theorem casesOfTimer (yes : timer op = true) :
    op = .Sleep ∨ op = .SleepUntil ∨ op = .SteadyMs := by
  cases op <;> simp_all [timer]

private theorem time (yes : timer op = true) (accept : HostSignatures.accepts op g = true) :
    g.effects = [.Time] := by
  rw [(HostSignatures.exactSignature accept).2.1]
  rcases casesOfTimer yes with rfl|rfl|rfl <;> rfl

theorem scanned (ok : noTimers p = true) : NoTimers p := by
  intro m k active a hit
  cases yes : timer a.op with
  | false => rfl
  | true =>
    obtain ⟨current,prep,_⟩ := Machine.checked hit
    have ready := prepared prep
    obtain ⟨decl,idx,sig,sub⟩ := ready.signature
    have builtin : p.fns.any service = true := by
      refine List.any_eq_true.mpr ⟨decl,List.mem_of_getElem? idx,?_⟩
      simp [service,(HostSignatures.bodyless sig).1,yes,sig]
    have perm : Schema.Effect.Time ∈ active.effects :=
      sub _ (by simp [time yes sig])
    have size : a.dst < active.locals.length := by
      apply Decidable.byContradiction
      intro late
      have slot := ready.destination
      simp [resultSlot,List.getElem?_eq_none (Nat.le_of_not_lt late)] at slot
    have capable : p.fns.any caller = true :=
      List.any_eq_true.mpr ⟨active,List.mem_of_getElem? current,
        Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr perm,
          List.any_eq_true.mpr ⟨a.dst,List.mem_range.mpr size,ready.destination⟩⟩⟩
    simp [noTimers,builtin,capable] at ok

@[cbv_eval] private theorem parseZero : "0".toInt? = some 0 := Int.toInt?_repr 0

/-- The zero arguments to sleep have the declared widths and use
    no caller slots. The monotonic clock requires no arguments. -/
private theorem inputs (yes : timer op = true) (p : Schema.Program)
    (f : Func) (s : Store) (dst : Nat) :
    ∃ args xs, List.mapM (readArg p f s) args = some xs ∧
      xs.map Actual.param = HostSignatures.params op ∧
      selectOutput xs = some (none,[]) ∧ independent f args dst none = true := by
  rcases casesOfTimer yes with rfl|rfl|rfl
  · exact ⟨[.Value (.Const (.Int "0" .U32))],[.scalar .U32 0],by cbv,rfl,rfl,rfl⟩
  · exact ⟨[.Value (.Const (.Int "0" .U64))],[.scalar .U64 0],by cbv,rfl,rfl,rfl⟩
  · exact ⟨[],[],rfl,rfl,rfl,rfl⟩

private theorem readyTimer (yes : timer op = true)
    (decl : p.fns[i]? = some g) (sig : HostSignatures.accepts op g = true)
    (active : p.fns[j]? = some f) (perm : f.effects.contains .Time = true)
    (slot : resultSlot f dst = true) :
    ∃ m k a, Machine.check p m k = some (f,a) ∧ a.op = op := by
  let s : Store := {locals := List.replicate (dst+1) empty}
  let m : Calls.State := {live := {fid := j,store := s},input := Calls.noInput}
  have free : available s dst = true := by
    simp [available,s,empty]
  obtain ⟨args,xs,read,layout,output,apart⟩ := inputs yes p f s dst
  let k : StmtKind := .Call (some dst) (.Fn i) args []
  let a : HostLive.Site := ⟨op,dst,i,xs,none,[]⟩
  have prep : prepare p f s k = some a := by
    simp [prepare,k,inspect,decl,HostDispatch.acceptsMetadata sig,sig,time yes sig,
      List.contains_iff_mem.mp perm,guard,slot,free,read,layout,output,apart,show clear s dst none = true from rfl,a]
  refine ⟨m,k,a,?_,rfl⟩
  simp [Machine.check,m,active,prep,Machine.writable,guard]

theorem scannedIff : noTimers p = true ↔ NoTimers p := by
  refine ⟨scanned,fun clear => ?_⟩
  unfold noTimers
  cases services : p.fns.any service <;> cases callers : p.fns.any caller <;> try rfl
  obtain ⟨decl,member,builtin⟩ := List.any_eq_true.mp services
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨active,member,capable⟩ := List.any_eq_true.mp callers
  obtain ⟨j,current⟩ := List.mem_iff_getElem?.mp member
  unfold service at builtin
  split at builtin <;> try contradiction
  obtain ⟨yes,sig⟩ := Bool.and_eq_true_iff.mp builtin
  obtain ⟨perm,slots⟩ := Bool.and_eq_true_iff.mp capable
  obtain ⟨dst,_,slot⟩ := List.any_eq_true.mp slots
  obtain ⟨m,k,a,hit,eq⟩ := readyTimer yes idx sig current perm slot
  have no := clear m k active a hit
  rw [eq,yes] at no
  contradiction

theorem hostScan : Local cur (Machine.engine obs) p f ↔ noTimers p = true :=
  hostIff.trans scannedIff.symm

theorem boxScan : Local cur (HostBox.engine obs oracle) p f ↔ noTimers p = true :=
  boxIff.trans scannedIff.symm

theorem reserveScan : Local cur (HostReserve.engine obs oracle) p f ↔ noTimers p = true :=
  reserveIff.trans scannedIff.symm

#print axioms scanned
#print axioms scannedIff
#print axioms hostScan
#print axioms boxScan
#print axioms reserveScan
end Makoto.S1.Cooperative.Network.Typed
