import EchoFixedControl

/-! One actual Raw.step for an activation with an external handle table.
    The caller's table stays with the suspended caller at a direct call.
    Restoring that caller requires the same table. On a non-aborting
    transition a consumed slot was live, and a return has no live slots. -/
namespace Makoto.S1.HostLive.FixedSlots
open Schema Raw
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev Table (α : Type) := Nat → Option α

def Active {α : Type} (p : Schema.Program) (f : Func) (s : Table α) (k : Spine Window) :=
  ∃ live, Scope p f live k ∧ Supports live s

def pending (f : Func) : Spine Window → Option Nat
  | .block w::_ => (machine.fetch w).bind fun x => dropping f x.1.kind
  | _ => none

def update {α : Type} (s : Table α) : Option Nat → Table α
  | none => s
  | some i => fun j => if j == i then none else s j

def Preserved {α : Type} (p : Schema.Program) (f : Func) (s : Table α)
    (d : Option Nat) (e : Event Window) : Prop :=
  match e.status with
  | .abort _ => True
  | _ => (∀ i, d = some i → ∃ h, s i = some h) ∧
    match e.mark with
    | .ret => d = none ∧ ∀ i, s i = none
    | .call | .descend => d = none ∧ ∃ up, e.state.saved.head? = some up ∧ Active p f s up.stack
    | _ => Active p f (update s d) e.state.live.stack

variable {α : Type} {s : Table α} {p : Schema.Program} {f : Func}
  {live : List Nat} {k : Spine Window} {c : Raw.Config Window} {l : Raw.Loop}
  {a : Advice} {b : Budget} {i : Nat} {w next : Window} {stmt : Stmt}

theorem setup (ok : check p f = true) (ready : Supports (roots f) s) (fid : Nat) :
    ∃ body, f.body = some body ∧ Active p f s (Raw.start machine fid body).stack := by
  obtain ⟨body,found,scope⟩ := checked ok
  exact ⟨body,found,_,scope,ready⟩

theorem removed (ready : Supports live s) (i : Nat) :
    Supports (erase live i) (update s (some i)) := by
  intro j
  by_cases eq : j = i
  · simp [eq,erase,update]
  · simp [erase,update,eq,ready j]

theorem elsewhere {d : Option Nat} (other : d ≠ some i) : update s d i = s i := by
  cases d with
  | none => rfl
  | some j =>
    have ne : i ≠ j := fun eq => other (by rw [eq])
    simp [update,ne]

private theorem actSafe {op : Raw.Op} (scope : Scope p f (roots f) c.live.stack)
    (ready : Supports (roots f) s) (ok : allowed p f op) :
    Preserved p f s none (Raw.act machine b c op) := by
  cases op with
  | next => exact ⟨by simp,_,scope,ready⟩
  | fault => trivial
  | switch => exact ⟨by simp,_,scope,ready⟩
  | enter code =>
    exact ⟨by simp,_,.block (by rw [machine.init]; exact ok) scope,ready⟩
  | loop l => exact ⟨by simp,_,.loop ok scope,ready⟩
  | call fid lock fold code =>
    rw [Raw.act]
    split
    · cases fold <;> trivial
    · cases fold
      all_goals exact ⟨by simp,rfl,_,rfl,_,scope,ready⟩
  | jump d leave =>
    rw [Raw.act]
    split
    · rename_i tail jump
      have post := unwound scope jump
      cases leave <;> exact ⟨by simp,_,post,ready⟩
    · trivial
  | ret => exact ok.elim

private theorem returned (ready : Supports [] s) (o : Option Schema.Operand)
    (site : Nat) (sp : Span) :
    Preserved p f s none (Raw.act machine b c (Raw.plan p a ⟨.Return o,site,sp⟩)) := by
  have empty : ∀ i, s i = none := by
    intro i
    have missing := ready i
    cases got : s i <;> simp_all
  simp only [Raw.plan]
  split
  · trivial
  rw [Raw.act]
  split
  · exact ⟨by simp,rfl,empty⟩
  · split <;> exact ⟨by simp,rfl,empty⟩

private theorem fetched (scope : Scope p f live (.block w :: k)) (ready : Supports live s)
    (found : machine.fetch w = some (stmt,next))
    (atNext : c.live.stack = .block next::k) :
    Preserved p f s (dropping f stmt.kind) (Raw.act machine b c (Raw.plan p a stmt)) := by
  have at' := atSite scope found
  obtain ⟨kind,site,sp⟩ := stmt
  rcases at' with ⟨ok,rfl,post⟩ | ⟨i,rfl,which,mem,post⟩ | ⟨o,rfl,rfl,_⟩
  · rw [retained ok]
    exact actSafe (by rw [atNext]; exact post) ready (planned ok)
  · rw [which]
    have nextScope : Scope p f (erase live i) c.live.stack := atNext.symm ▸ post
    have got := Option.isSome_iff_exists.mp ((ready i).mpr mem)
    simp only [Raw.plan,atom]
    split
    · trivial
    · exact ⟨by rintro j h; cases h; exact got,_,nextScope,removed ready i⟩
  · exact returned ready o site sp

private theorem fetchSafe (scope : Scope p f live (.block w :: k))
    (top : c.live.stack = .block w::k) (ready : Supports live s) :
    Preserved p f s (pending f c.live.stack)
      (Raw.fetch machine p b a c k (machine.fetch w)) := by
  rw [top]
  cases found : machine.fetch w with
  | none =>
    simp only [pending,found,Option.bind_none]
    exact ⟨by simp,_,heads scope found,ready⟩
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    simp only [pending,found,Option.bind_some,Raw.fetch]
    split
    · rename_i pause
      have no : dropping f stmt.kind = none := by
        obtain ⟨⟨lock,_⟩,_⟩ := Bool.and_eq_true_iff.mp pause |>.imp_left Bool.and_eq_true_iff.mp
        unfold Raw.locking at lock
        cases tag : stmt.kind <;> first | rfl | (rw [tag] at lock; contradiction)
      rw [no]
      have held : Scope p f live c.live.stack := top.symm ▸ scope
      exact ⟨by simp,_,held,ready⟩
    · split
      · trivial
      · exact fetched scope ready found rfl

private theorem phaseSafe (loop : LoopOK p f l) (rest : Scope p f (roots f) k)
    (ready : Supports (roots f) s) (q : Phase) :
    Preserved p f s none (phaseStep machine b a c k l q) := by
  cases q with
  | top =>
    rw [phaseStep]
    split
    · trivial
    · exact ⟨by simp,_,.block (by rw [machine.init]; exact loop.1) (.loop loop rest),ready⟩
  | head =>
    rw [phaseStep]
    split
    · trivial
    split
    · exact ⟨by simp,_,.block (by rw [machine.init]; exact loop.2.2) (.loop loop rest),ready⟩
    · exact ⟨by simp,_,rest,ready⟩
  | body => exact ⟨by simp,_,.loop loop rest,ready⟩

theorem advance (active : Active p f s c.live.stack) (b : Budget) (a : Advice) :
    Preserved p f s (pending f c.live.stack) (Raw.step machine p b a c) := by
  obtain ⟨live,scope,ready⟩ := active
  cases top : c.live.stack with
  | nil => rw [top] at scope; cases scope
  | cons x k =>
    cases x with
    | block w =>
      rw [top] at scope
      rw [← top,Raw.step]
      conv => rhs; arg 6; rw [top]
      exact fetchSafe scope top ready
    | loop l q first =>
      rw [top] at scope
      cases scope with
      | loop ok rest =>
        rw [Raw.step,top]
        exact phaseSafe ok rest ready q

#print axioms setup
#print axioms removed
#print axioms elsewhere
#print axioms advance
end Makoto.S1.HostLive.FixedSlots
