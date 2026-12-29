import HostHeapAliasEffect

/-! Recompose the effects at actual program counters. A block pop
    spends one unit of interpreter fuel without charging a Core tick.
    The switch advice is determined by the actual pending root. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def perform (a : Interface) (o : Heap.Oracle) (p : Schema.Program) (f : Func)
    (s : State) (k : StmtKind) : Except Full.Fault (Reply State Full.Value) :=
  match k with
  | .Switch .. =>
    match SharedHeap.choose f a s k, observed s with
    | some (t,_),some (.allocated v) => .ok {data := t,advice := {arm := if v.isSome then 0 else 1}}
    | _,_ => .error .invalid
  | _ => Shared.perform a o p f s k

def engine (a : Interface) (o : Heap.Oracle) : Engine State Full.Value Full.Fault :=
  {Shared.engine a o with perform := perform a o}

def Run (p : Schema.Program) (f : Func) (a : Interface) (o : Heap.Oracle)
    (c : Config Window) (s last : State) (ticks frames : Nat) :=
  ∀ (b : Budget) (fuel : Nat), c.ticks ≤ b.steps →
    match drive machine (engine a o) p f b fuel c s with
    | .rejected why .. => why = .limit ∧ (b.steps < ticks ∨ fuel < frames)
    | .success out =>
      Full.Correct machine (engine a o) p f b c s out ∧
      out.value = Full.unit ∧ out.memory = last ∧ out.state.ticks = ticks ∧
      out.history.length = frames ∧ ∀ t ∈ out.history, Good t

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {s t last : State} {c d : Config Window} {advice : Advice} {mark : Mark}
    {ticks frames : Nat}

theorem blankTyped {s : State} (slots : s.data.store.locals = (blank f).locals) :
    Full.typed p f s.data.store = true := by
  simp only [Full.typed,slots,blank,List.length_replicate,beq_self_eq_true,Bool.true_and]
  apply List.all_eq_true.mpr
  intro ⟨x,decl⟩ inside
  have eq : x = Full.empty := List.eq_of_mem_replicate (List.of_mem_zip inside).1
  subst x
  rfl

theorem validStep (kept : SharedHeap.Kept s t) (emptySlots : t.data.store.locals = (blank f).locals)
    (paid : s.data.store.retired <:+ t.data.store.retired) :
    Full.valid (engine a o) p f s t := by
  have books (u : State) : (engine a o).books u = u.books := Shared.books (a := a) (o := o) u
  unfold Full.valid
  rw [books,books]
  exact ⟨blankTyped (s := t) emptySlots,kept.2,kept.1.owners,paid⟩

theorem precede (reply : effectAt machine (engine a o) p f s c.live.stack =
      .ok {data := t,advice := advice})
    (choice : advice ∈ Full.policy.choices (erase machine c))
    (typed : Full.valid (engine a o) p f s t) (safe : Good t) (room : d.ticks ≤ ticks)
    (cost : ∀ b, c.ticks ≤ b.steps → spent machine b c = decide (b.steps < d.ticks))
    (jump : ∀ b, d.ticks ≤ b.steps → step machine p b advice c = ⟨mark,.running,d⟩)
    (after : Run p f a o d t last ticks frames) :
    Run p f a o c s last ticks (frames+1) := by
  intro b fuel time
  cases fuel with
  | zero => exact ⟨rfl,.inr (Nat.succ_pos _)⟩
  | succ k =>
    rw [drive,cost b time]
    by_cases enough : b.steps < d.ticks
    · rw [if_pos (decide_eq_true enough)]
      exact ⟨rfl,.inl (Nat.lt_of_lt_of_le enough room)⟩
    rw [if_neg (by simp [enough])]
    have more := Nat.le_of_not_gt enough
    have event := jump b more
    simp only [reply,event,typed.1,if_true]
    have rest := after b k more
    cases ran : drive machine (engine a o) p f b k d t with
    | rejected why site count =>
      rw [ran] at rest
      exact ⟨rest.1,rest.2.imp_right Nat.succ_lt_succ⟩
    | success out =>
      rw [ran] at rest
      obtain ⟨⟨allowed,control,size,final,cuts,cut,all⟩,value,store,timing,length,good⟩ := rest
      refine ⟨⟨⟨choice,?_⟩,?_,congrArg Nat.succ size,Full.ended typed final,t::cuts,?_,?_⟩,
        value,store,timing,congrArg Nat.succ length,?_⟩
      · simp only [event]
        exact fun _ => allowed
      · simp [run,event,continuing,control]
      · exact congrArg (t :: ·) cut
      · intro u member
        rcases List.mem_cons.mp member with rfl|member
        · exact typed
        · exact Full.composed typed (all u member)
      · intro u member
        rcases List.mem_cons.mp member with rfl|member
        · exact safe
        · exact good u member

#print axioms validStep
#print axioms precede

end Makoto.S1.HostReserve.Shared.Alias
