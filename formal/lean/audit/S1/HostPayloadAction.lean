import HostPayloadDelta

/-! The selected frame and affected slots suffice. A successful
    lock operation must account for the post-callback payload as
    well as its returned value. Atomic actions use the committed
    pair, including the actual comparison outcome. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s t : State}
    {a b : Tasks.Pool Q V} {i j tag root : Nat}
    {q : Q} {m : Tasks.Machine Q V F} {spec : Tasks.Spec Q V}

variable {keep : State → Prop} [DecidableEq V] {read : Tasks.Cell V → List Nat}

def Local (keep : State → Prop) (v : View Q V) (read : Tasks.Cell V → List Nat) (machine : Tasks.Machine Q V F)
    (a : Tasks.Pool Q V) (s : State) (q : Q) : Tasks.Action Q V F → Prop
  | .next dest => ∃ t, keep t ∧ Balance s t (v.stack q) (v.stack dest)
  | .host reply k => ∀ x, reply x → ∃ t, keep t ∧ Balance s t (v.stack q) (v.stack (k x))
  | .fault _ => True
  | .ret x => ∃ t, keep t ∧ Balance s t (v.stack q) (v.result x)
  | .spawn _ child k =>
    (∃ t, keep t ∧ Balance s t (v.stack q) (v.stack (k none))) ∧
    ∃ t, keep t ∧ Balance s t (v.stack q) (v.stack (k (some a.tasks.next)) ++ v.stack child)
  | .join j tag k => ∀ x, a.tasks.read j = some (.done tag x) →
    ∃ t, keep t ∧ Balance s t (v.stack q ++ v.result x) (v.stack (k x))
  | .newCell c k => ∃ t, keep t ∧ Balance s t (v.stack q) (v.stack (k a.cells.next) ++ read c)
  | .intoInner j kind tag k => ∀ x, a.cells.read j = some ⟨kind,tag,x⟩ →
    ∃ t, keep t ∧ Balance s t (v.stack q ++ read ⟨kind,tag,x⟩) (v.stack (k x))
  | .withLock j tag call => ∀ old o after result, a.cells.read j = some ⟨.mutex,tag,old⟩ →
    call.body old o (.ok (after,result)) →
    ∃ t, keep t ∧ Balance s t (v.stack q ++ read ⟨.mutex,tag,old⟩)
      (v.stack (call.resume result) ++ read ⟨.mutex,tag,after⟩)
  | .atomic j tag op => ∀ x, a.cells.read j = some ⟨.atomic,tag,x⟩ →
    let step := op.commit (machine.wrap tag) x
    ∃ t, keep t ∧ Balance s t (v.stack q ++ read ⟨.atomic,tag,x⟩)
      (v.stack step.1 ++ read ⟨.atomic,tag,step.2⟩)

def Moved (keep : State → Prop) (view : View Q V) (read : Tasks.Cell V → List Nat)
    (s : State) (a b : Tasks.Pool Q V) :=
  ∃ t old new, keep t ∧ Balance s t old new ∧ Delta view read a b old new

theorem moved {act : Tasks.Action Q V F} (valid : a.Valid spec root)
    (hit : a.tasks.read i = some (.live tag q))
    (ok : Local keep view read m a s q act)
    (step : Tasks.Fire m a i tag act (.running b)) : Moved keep view read s a b := by
  have idx := (valid.tasks.2 _ _ hit).1.2
  cases step with
  | next =>
    obtain ⟨t,holds,pay⟩ := ok
    exact ⟨t,_,_,holds,pay,change hit idx _⟩
  | host yes =>
    obtain ⟨t,holds,pay⟩ := ok _ yes
    exact ⟨t,_,_,holds,pay,change hit idx _⟩
  | finish =>
    obtain ⟨t,holds,pay⟩ := ok
    exact ⟨t,_,_,holds,pay,change hit idx _⟩
  | spawnNo =>
    obtain ⟨t,holds,pay⟩ := ok.1
    exact ⟨t,_,_,holds,pay,change hit idx _⟩
  | spawnYes =>
    obtain ⟨t,holds,pay⟩ := ok.2
    exact ⟨t,_,_,holds,pay,fork hit idx _ _⟩
  | join done =>
    obtain ⟨t,holds,pay⟩ := ok _ done
    exact ⟨t,_,_,holds,pay,reap hit idx done (valid.tasks.2 _ _ done).1.2 _⟩
  | newCell =>
    obtain ⟨t,holds,pay⟩ := ok
    exact ⟨t,_,_,holds,pay,deposit hit idx _ _⟩
  | intoInner found =>
    obtain ⟨t,holds,pay⟩ := ok _ found
    have delta := exchange (view := view) (read := read) hit idx found
      (valid.cells.2 _ _ found).1.2
    refine ⟨t,_,_,holds,pay,?_⟩
    simpa only [held,List.append_nil] using delta _ none
  | withLock found ran =>
    obtain ⟨t,holds,pay⟩ := ok _ _ _ _ found ran
    exact ⟨t,_,_,holds,pay,exchange hit idx found (valid.cells.2 _ _ found).1.2 _ _⟩
  | atomic found =>
    obtain ⟨t,holds,pay⟩ := ok _ found
    exact ⟨t,_,_,holds,pay,exchange hit idx found (valid.cells.2 _ _ found).1.2 _ _⟩

#print axioms moved
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
