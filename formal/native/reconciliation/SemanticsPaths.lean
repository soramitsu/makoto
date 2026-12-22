import SemanticsFlow
namespace NiuePay.SemanticsFlow
set_option autoImplicit false

inductive Exit where
  | ret | trap | test (yes no : Nat) | jump (dst : List Nat)
  deriving Inhabited

structure Block where
  distance : Nat
  required : Nat
  ops : List Op
  exit : Exit
  deriving Inhabited

def entry (b : Block) : View := ⟨b.required,0 < b.distance⟩

def edge (f : Proc) (p : Array Block) (n : Nat) (v : View) (j : Nat) : Bool :=
  match p[j]? with
  | none => false
  | some b =>
    b.required &&& v.ready == b.required &&
    (!v.pending || (0 < b.distance && (f.cleanup || n == 0 || b.distance < n)))

def exits (f : Proc) (p : Array Block) (b : Block) (v : View) : Bool :=
  match b.exit with
  | .ret => !v.pending || f.risk || f.cleanup
  | .trap => !v.pending
  | .test yes no =>
    (!v.pending || edge f p b.distance v yes) &&
    edge f p b.distance {v with pending := false} no
  | .jump js => !js.isEmpty && js.all (edge f p b.distance v)

def scan (f : Proc) (p : Array Block) (b : Block) (v : View) : List Op → Bool
  | [] => exits f p b v
  | a::as => allowed f v a && scan f p b (advance v a) as

def validate (f : Proc) (p : Array Block) : Bool :=
  match p[0]? with
  | none => false
  | some b => b.required == 0 && (!f.cleanup || 0 < b.distance) &&
    p.toList.all fun c => scan f p c (entry c) c.ops

/-- The control semantics observes actual flags, never block annotations. -/
inductive Transfer (flag : Bool) : Exit → Nat → Prop where
  | test (u v : Nat) : Transfer flag (.test u v) (if flag then u else v)
  | jump {i : Nat} {js : List Nat} : i ∈ js → Transfer flag (.jump js) i

inductive Reach (f : Proc) (p : Array Block) : Block → List Op → State → Prop where
  | start {b : Block} {flag : Bool} (h : p[0]? = some b) (init : flag → f.cleanup) :
    Reach f p b b.ops ⟨fun _ => False,flag⟩
  | next {b : Block} {a : Op} {as : List Op} {s t : State} :
    Reach f p b (a::as) s → Effect s a t → Reach f p b as t
  | enter {b c : Block} {j : Nat} {s : State} :
    Reach f p b [] s → Transfer s.pending b.exit j → p[j]? = some c → Reach f p c c.ops s

variable {f : Proc} {p : Array Block} {b c : Block} {n j : Nat} {v : View} {s t : State}
  {as : List Op} {a : Op}

def Landing (f : Proc) (n : Nat) (s : State) (b : Block) : Prop :=
  Covers (entry b) s ∧ (s.pending → f.cleanup = false → 0 < n → b.distance < n)

theorem lands (h : edge f p n v j) (cov : Covers v s) :
    ∃ d, p[j]? = some d ∧ Landing f n s d := by
  unfold edge at h
  cases hj : p[j]? with
  | none => simp [hj] at h
  | some d =>
    simp [hj] at h
    obtain ⟨mask,transfer⟩ := h
    refine ⟨d,rfl,⟨fun i bit => cov.1 i ?_,fun flag => ?_⟩,fun flag admin pos => ?_⟩
    · have eq := congrArg (fun x : Nat => x.testBit i) mask
      change d.required.testBit i = true at bit
      simpa [Nat.testBit_and,bit] using eq
    · exact decide_eq_true <| (transfer.resolve_left (by simp [cov.2 flag])).1
    · have h := (transfer.resolve_left (by simp [cov.2 flag])).2
      simp [admin,Nat.ne_of_gt pos] at h
      exact h

theorem moves (cov : Covers v s) (h : exits f p b v) (tr : Transfer s.pending b.exit j) :
    ∃ d, p[j]? = some d ∧ Landing f b.distance s d := by
  unfold exits at h
  generalize b.exit = x at h tr
  cases tr with
  | jump i =>
    exact lands (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ i) cov
  | test u w =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp h
    split
    · rename_i h'
      exact lands ((Bool.or_eq_true ..).mp yes |>.resolve_left (by simp [cov.2 h'])) cov
    · rename_i h'
      exact lands no ⟨cov.1,fun x => (h' x).elim⟩

theorem blockChecked (checked : validate f p) (atBlock : p[j]? = some b) :
    scan f p b (entry b) b.ops := by
  unfold validate at checked
  split at checked
  · contradiction
  · obtain ⟨i,rfl⟩ := Array.getElem?_eq_some_iff.mp atBlock
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _
      (by simp)

theorem invariant (checked : validate f p) (path : Reach f p b as s) :
    ∃ u, Covers u s ∧ scan f p b u as := by
  induction path with
  | @start c flag h init =>
    refine ⟨entry c,?_,blockChecked checked h⟩
    simp [validate,h] at checked
    constructor
    · simp [entry,checked.1.1]
    · intro exc
      simp [entry,checked.1.2.resolve_left (by simp [init exc])]
  | next _ step ih =>
    rcases ih with ⟨u,cov,h⟩
    exact ⟨_,forward cov step,(Bool.and_eq_true_iff.mp h).2⟩
  | enter _ tr hj ih =>
    rcases ih with ⟨u,cov,h⟩
    obtain ⟨d,hd,land⟩ := moves cov h tr
    rw [hj] at hd
    cases hd
    exact ⟨_,land.1,blockChecked checked hj⟩

theorem allPaths (checked : validate f p) (path : Reach f p b (a::as) s) : Legal f s a := by
  obtain ⟨u,cov,h⟩ := invariant checked path
  exact legal cov (Bool.and_eq_true_iff.mp h).1

theorem destinations (checked : validate f p) (path : Reach f p b [] s)
    (tr : Transfer s.pending b.exit j) :
    ∃ d, p[j]? = some d ∧ Landing f b.distance s d := by
  obtain ⟨u,cov,h⟩ := invariant checked path
  exact moves cov h tr

theorem returns (checked : validate f p) (path : Reach f p b [] s)
    (h : s.pending) (normal : f.cleanup = false) :
    b.exit ≠ .trap ∧ (b.exit = .ret → f.risk) := by
  obtain ⟨u,cov,ok⟩ := invariant checked path
  constructor
  · intro bad
    simp [scan,exits,bad,cov.2 h] at ok
  · intro ret
    simpa [scan,exits,ret,cov.2 h,normal] using ok

#print axioms lands
#print axioms moves
#print axioms invariant
#print axioms allPaths
#print axioms destinations
#print axioms returns
end NiuePay.SemanticsFlow
