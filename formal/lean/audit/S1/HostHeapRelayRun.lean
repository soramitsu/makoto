import HostHeapRelayTransfer

/-! The control stack still comes from the raw window machine. The
    parallel stack records only the declarations needed for local
    layout and for the caller's checked return destination. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def pack (c : List Link) (d : Except Full.Fault (Reply State Full.Value)) :
    Except Full.Fault (Reply Scope Full.Value) :=
  d.map fun v => {data := ⟨c,v.data⟩,advice := v.advice,result := v.result}

def useFrame : Option Scope → Except Full.Fault (Reply Scope Full.Value)
  | some t => .ok {data := t}
  | none => .error .invalid

def perform (a : Interface) (o : Heap.Oracle) (p : Schema.Program) (f : Func) (s : Scope)
    (k : StmtKind) : Except Full.Fault (Reply Scope Full.Value) :=
  match route p k with
  | some (d,i,j) => useFrame (invoke p f s d i j)
  | none =>
    match k,s.chain with
    | .Return (some (.Move x)),link::tail =>
      useFrame ((restore (layout f tail) link.fn s.mem link.dst x).map fun t => ⟨tail,t⟩)
    | .Return _,_::_ => .error .invalid
    | _,_ => pack s.chain (Alias.perform a o p (current f s.chain) s.mem k)

def engine (a : Interface) (o : Heap.Oracle) : Engine Scope Full.Value Full.Fault where
  perform := perform a o
  branch _ _ := .error .invalid
  shape p f s := Full.typed p (layout f s.chain) s.mem.data.store
  finish p f s v := s.chain.isEmpty && s.mem.cells.isEmpty && Full.finish p f s.mem.data.store v
  owned s := (Shared.engine a o).owned s.mem
  gone s := s.mem.data.store.retired
  held := Full.Value.owners
  invalid := .invalid
  limit := .limit
  stuck := .trapped

def Run (bound : Nat) (p : Schema.Program) (f : Func) (a : Interface) (o : Heap.Oracle)
    (c : Config Window) (s last : Scope) (ticks frames : Nat) :=
  ∀ (b : Budget) (fuel : Nat), bound ≤ b.depth → c.ticks ≤ b.steps →
    match drive machine (engine a o) p f b fuel c s with
    | .rejected why .. => why = .limit ∧ (b.steps < ticks ∨ fuel < frames)
    | .success out =>
      Full.Correct machine (engine a o) p f b c s out ∧
      out.value = Full.unit ∧ out.memory = last ∧ out.state.ticks = ticks ∧
      out.history.length = frames ∧ ∀ t ∈ out.history, Good t.mem

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {s t last : Scope} {c d : Config Window} {advice : Advice} {mark : Mark}
    {ticks frames bound : Nat}

theorem books (s : Scope) : (engine a o).books s = s.mem.books := Shared.books (a := a) (o := o) _

theorem validStep (kept : SharedHeap.Kept s.mem t.mem)
    (slots : t.mem.data.store.locals = (blank (layout f t.chain)).locals)
    (paid : s.mem.data.store.retired <:+ t.mem.data.store.retired) :
    Full.valid (engine a o) p f s t := by
  unfold Full.valid
  rw [books,books]
  exact ⟨Alias.blankTyped (s := t.mem) slots,kept.2,kept.1.owners,paid⟩

theorem precede (reply : effectAt machine (engine a o) p f s c.live.stack =
      .ok {data := t,advice := advice})
    (choice : advice ∈ Full.policy.choices (erase machine c))
    (typed : Full.valid (engine a o) p f s t) (safe : Good t.mem) (room : d.ticks ≤ ticks)
    (cost : ∀ b, c.ticks ≤ b.steps → spent machine b c = decide (b.steps < d.ticks))
    (jump : ∀ b, bound ≤ b.depth → d.ticks ≤ b.steps → step machine p b advice c = ⟨mark,.running,d⟩)
    (after : Run bound p f a o d t last ticks frames) :
    Run bound p f a o c s last ticks (frames+1) := by
  intro b fuel depth time
  cases fuel with
  | zero => exact ⟨rfl,.inr (Nat.succ_pos _)⟩
  | succ k =>
    rw [drive,cost b time]
    by_cases enough : b.steps < d.ticks
    · rw [if_pos (decide_eq_true enough)]
      exact ⟨rfl,.inl (Nat.lt_of_lt_of_le enough room)⟩
    rw [if_neg (by simp [enough])]
    have more := Nat.le_of_not_gt enough
    have event := jump b depth more
    simp only [reply,event,typed.1,if_true]
    have rest := after b k depth more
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
end Makoto.S1.HostReserve.Shared.Relay
