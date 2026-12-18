import Soundness

/-! A forward generator over the same statements as Run. Guards are
semantic predicates, not strings or references to a solver context.
A path relates the incoming state to a fresh version of every output. -/
namespace Makoto.S1.Forward

variable {S V : Type}

inductive Kind where
  | domain | assertion | unreachable | precondition | descent
  | invariantEntry | preserved | termination | postcondition
  deriving DecidableEq

structure Goal (S : Type) where
  kind : Kind
  claim : S → Prop

structure Report (S V : Type) where
  goals : List (Goal S)
  path : S → S → Flow V → Prop

def holds (gs : List (Goal S)) (s : S) := ∀ g ∈ gs, g.claim s

def guardBy (edge : S → S → Prop) (gs : List (Goal S)) : List (Goal S) :=
  gs.map fun g => ⟨g.kind,fun s => ∀ t, edge s t → g.claim t⟩

theorem guard_exact (edge : S → S → Prop) (gs : List (Goal S)) (s : S) :
    holds (guardBy edge gs) s ↔ ∀ t, edge s t → holds gs t := by
  simp [holds,guardBy]
  exact ⟨fun h t ht g hg => h g hg t ht, fun h g hg t ht => h t ht g hg⟩

theorem append_exact (a b : List (Goal S)) (s : S) :
    holds (a ++ b) s ↔ holds a s ∧ holds b s := by
  simp [holds, or_imp, forall_and]

def finished (x : S → Flow V) : Report S V :=
  ⟨[], fun s t y => t = s ∧ y = x s⟩

def sequence (a b : Report S V) : Report S V :=
  ⟨a.goals ++ guardBy (fun s u => a.path s u .next) b.goals,
    fun s t x => (a.path s t x ∧ x ≠ .next) ∨
      ∃ u, a.path s u .next ∧ b.path u t x⟩

def branch (test : S → Bool) (a b : Report S V) : Report S V :=
  ⟨guardBy (fun s t => test s = true ∧ t = s) a.goals ++
    guardBy (fun s t => test s = false ∧ t = s) b.goals,
    fun s t x => (test s = true ∧ a.path s t x) ∨ (test s = false ∧ b.path s t x)⟩

def optional (total : Bool) (g : Goal S) : List (Goal S) := if total then [g] else []

def loop (total : Bool) (inv : S → Prop) (ord : Order S) (body : Report S V) : Report S V :=
  let onBack (P : S → S → Prop) := fun (_ : S) =>
    ∀ u t x, inv u → body.path u t x → back x = true → P u t
  ⟨[⟨.invariantEntry,inv⟩] ++ guardBy (fun _ u => inv u) body.goals ++
    [⟨.preserved,onBack fun _ t => inv t⟩] ++
    optional total ⟨.termination,onBack fun u t => ord.less t u⟩,
    fun _ t x => ∃ u y, inv u ∧ body.path u t y ∧ back y = false ∧ x = unwind y⟩

def call (p : Program S V) (caller : Nat × S) (id : Nat) (enter : S → S)
    (resume : S → S → V → S) : Report S V :=
  ⟨[⟨.precondition,fun s => (p.lookup id).pre (enter s)⟩] ++
    optional (p.lookup caller.1).total ⟨.descent,fun s =>
      (p.lookup id).total = true ∧ p.order.less (id,enter s) caller⟩,
    fun s t x => x = .next ∧ ∃ u v, (p.lookup id).post (enter s) u v ∧ t = resume s u v⟩

def emit (p : Program S V) (caller : Nat × S) : Code S V → Report S V
  | .skip => finished fun _ => .next
  | .ret v => finished fun s => .ret (v s)
  | .brk n => finished fun _ => .brk n
  | .cont n => finished fun _ => .cont n
  | .act op => ⟨[⟨.domain,op.domain⟩],fun s t x => op.post s t ∧ x = .next⟩
  | .abort _ => ⟨[⟨.unreachable,fun _ => False⟩], fun _ _ _ => False⟩
  | .check assertion =>
    ⟨[⟨.assertion,assertion⟩],fun s t x => t = s ∧ x = .next⟩
  | .seq a b => sequence (emit p caller a) (emit p caller b)
  | .branch test a b => branch test (emit p caller a) (emit p caller b)
  | .loop inv ord body => loop (p.lookup caller.1).total inv ord (emit p caller body)
  | .call id enter resume => call p caller id enter resume

def establishes (r : Report S V) (q : Post S V) (s : S) :=
  holds r.goals s ∧ ∀ t x, r.path s t x → q t x

private theorem seq_exact (a b : Report S V) (q : Post S V) (s : S) :
    establishes (sequence a b) q s ↔ establishes a (thenPost (establishes b q) q) s := by
  simp only [establishes,sequence,append_exact,guard_exact]
  constructor
  · rintro ⟨⟨first,rest⟩,paths⟩
    refine ⟨first,?_⟩
    intro t x path
    by_cases h : x = .next
    · subst x
      exact ⟨rest t path,fun u y k => paths u y (.inr ⟨t,path,k⟩)⟩
    · have out := paths t x (.inl ⟨path,h⟩)
      cases x <;> first | contradiction | exact out
  · rintro ⟨first,paths⟩
    refine ⟨⟨first,fun t h => (paths t .next h).1⟩,?_⟩
    rintro t x (⟨path,h⟩ | ⟨u,normal,path⟩)
    · have out := paths t x path
      cases x <;> first | contradiction | exact out
    · exact (paths u .next normal).2 t x path

private theorem branch_exact (test : S → Bool) (a b : Report S V) (q : Post S V) (s : S) :
    establishes (branch test a b) q s ↔
      (test s = true → establishes a q s) ∧ (test s = false → establishes b q s) := by
  cases h : test s <;> simp [establishes,branch,append_exact,guard_exact,h]

private theorem optional_exact (total : Bool) (g : Goal S) (s : S) :
    holds (optional total g) s ↔ (total = true → g.claim s) := by
  cases total <;> simp [optional,holds]

private theorem one (g : Goal S) (s : S) : holds [g] s ↔ g.claim s := by simp [holds]

private theorem loop_exact (total : Bool) (inv : S → Prop) (ord : Order S)
    (a : Report S V) (q : Post S V) (s : S) :
    establishes (loop total inv ord a) q s ↔
      inv s ∧ ∀ u, inv u → establishes a (loopPost total inv ord u q) u := by
  simp only [establishes,loop,append_exact,guard_exact,one,optional_exact]
  constructor
  · rintro ⟨⟨⟨⟨entry,body⟩,preserved⟩,decrease⟩,exits⟩
    refine ⟨entry,fun u valid => ⟨body u valid,?_⟩⟩
    intro t x path
    unfold loopPost
    split
    · rename_i again
      exact ⟨preserved u t x valid path again,fun h => decrease h u t x valid path again⟩
    · rename_i stop
      exact exits _ _ ⟨u,x,valid,path,by simpa using stop,rfl⟩
  · rintro ⟨entry,body⟩
    refine ⟨⟨⟨⟨entry,fun u h => (body u h).1⟩,?_⟩,?_⟩,?_⟩
    · intro u t x valid path again
      have ok := (body u valid).2 t x path
      rw [loopPost, if_pos again] at ok
      exact ok.1
    · intro totalNow u t x valid path again
      have ok := (body u valid).2 t x path
      rw [loopPost, if_pos again] at ok
      exact ok.2 totalNow
    · rintro t x ⟨u,y,valid,path,stop,rfl⟩
      simpa [loopPost,stop] using (body u valid).2 t y path

theorem exact_wp (p : Program S V) (caller : Nat × S) (c : Code S V) (q : Post S V) (s : S) :
    establishes (emit p caller c) q s ↔ wp p caller c q s := by
  induction c generalizing q s with
  | seq a b left right =>
    rw [emit,seq_exact,wp]
    have same : establishes (emit p caller b) q = wp p caller b q :=
      funext fun t => propext (right q t)
    rw [same,left]
  | branch test a b yes no => simp only [emit,branch_exact,wp,yes,no]
  | loop inv ord body ih => simp only [emit,loop_exact,wp,ih]
  | call id enter resume =>
    simp only [emit,establishes,call,append_exact,one,optional_exact,wp]
    constructor
    · rintro ⟨⟨pre,dec⟩,paths⟩
      exact ⟨pre,dec,fun u v post => paths _ _ ⟨rfl,u,v,post,rfl⟩⟩
    · rintro ⟨pre,dec,rest⟩
      refine ⟨⟨pre,dec⟩,?_⟩
      rintro _ _ ⟨rfl,u,v,post,rfl⟩
      exact rest _ _ post
  | _ => simp [establishes,emit,finished,holds,wp]

def generate (p : Program S V) (id : Nat) (s : S) : List (Goal S) :=
  let r := emit p (id,s) (p.lookup id).body
  r.goals ++ [⟨.postcondition,fun u => ∀ t x, r.path u t x → returns (p.lookup id) u t x⟩]

def AllGoals (p : Program S V) : Prop :=
  ∀ id s, (p.lookup id).pre s → holds (generate p id s) s

theorem exact (p : Program S V) : AllGoals p ↔ S1.AllGoals p := by
  unfold AllGoals S1.AllGoals
  simp only [generate,append_exact,one]
  exact forall_congr' fun id => forall_congr' fun s =>
    imp_congr_right fun _ => exact_wp p (id,s) (p.lookup id).body (returns (p.lookup id) s) s

theorem sound {p : Program S V} (goals : AllGoals p) : Correct p :=
  S1.sound ((exact p).mp goals)

end Makoto.S1.Forward
