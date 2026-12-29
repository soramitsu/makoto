import DataCallGuardFlow

/-! Track the required facts on suspended blocks separately from
    the facts used in the selected arm. A pending test is local to
    one block and cannot leak to the enclosing continuation. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {routes : Routes} {p : Program} {s t : State} {d e : Change} {i j k h n : Nat}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {a : StmtKind}
    {m : Store} {b : Budget} {f g : Func} {c z : Config Window}
    {pairs : List (Nat × Nat)} {yes no : Block} {positive : Bool}

open Facts (prune)
variable {sites : List Site} {fid : Nat} {u v out : Pairs} {mark : Mark}
    {l : Loop} {phase : Phase} {sp : Spine Window} {w next : Window} {x : Stmt}

def need (stable test last : Pairs) : Phase → Pairs
  | .top => stable
  | .head => test
  | .body => last

def targets (stable test : Pairs) : Phase → Pairs × Pairs
  | .head => ([],[])
  | _ => (stable,test)

inductive Stack (p : Program) (sites : List Site) (fid : Nat) :
    Routes → Pairs → Mark → Spine Window → Prop where
  | nil {u : Pairs} : Stack p sites fid [] u none []
  | block {routes : Routes} {u v out : Pairs} {flag : Mark} {w : Window} {k : Spine Window}
      (enough : v ⊆ u) (code : Code p sites fid routes v flag (machine.rest w) out)
      (tail : Stack p sites fid routes out none k) : Stack p sites fid routes u flag (.block w::k)
  | loop {routes : Routes} {u stable test last : Pairs} {l : Loop} {k : Spine Window} {q : Phase} {first : Bool}
      (enough : need stable test last q ⊆ u) (safe : reads l.cond = true)
      (head : Code p sites fid (([],[])::routes) stable none l.head test)
      (body : Code p sites fid ((stable,test)::routes) test none l.body last) (back : stable ⊆ last)
      (tail : Stack p sites fid routes test none k) : Stack p sites fid (targets stable test q::routes) u none (.loop l q first::k)

def Here (p : Program) (sites : List Site) (fid : Nat) (m : Store) (sp : Spine Window) :=
  ∃ u flag, Facts.Valid m u ∧ Flag m flag ∧ ∃ routes, Stack p sites fid routes u flag sp

theorem subset (sub : v ⊆ u) (valid : Facts.Valid m u) : Facts.Valid m v :=
  fun q mem => valid q (sub mem)

theorem weaken (stack : Stack p sites fid routes v mark sp) (more : v ⊆ u) :
    Stack p sites fid routes u mark sp := by
  cases stack with
  | nil => exact .nil
  | block ok code tail => exact .block (List.Subset.trans ok more) code tail
  | loop ok safe head body back tail => exact .loop (List.Subset.trans ok more) safe head body back tail

theorem started {code : Block}
    (ok : Code p sites fid routes u none code out) (tail : Stack p sites fid routes out none sp) :
    Stack p sites fid routes u none (.block (machine.start code) :: sp) := by
  apply Stack.block (v := u) (fun _ h => h) _ tail
  simpa [machine] using ok

theorem entered {code : Block} {lock : Bool}
    (ok : Code p sites fid [] [] none code out) :
    Here p sites fid m (start machine fid code lock).stack :=
  ⟨[],none,by intro _ h; contradiction,trivial,[],started ok .nil⟩

theorem redirect {leave : Bool} {depth : Nat} {dest : Spine Window}
    (stack : Stack p sites fid routes out none sp)
    (allowed : allows routes depth leave u = true)
    (ok : unwind leave depth sp = .ok dest) :
    ∃ after, Stack p sites fid after u none dest := by
  generalize eq : (none : Mark) = flag at stack
  induction stack generalizing depth with
  | nil => contradiction
  | block _ _ _ ih => cases eq; exact ih allowed (by simpa only [unwind] using ok) rfl
  | @loop rs _ stable test last l k q first enough safe head body back tail ih =>
    cases depth with
    | succ depth =>
      rw [allows,List.getElem?_cons_succ] at allowed
      exact ih (depth := depth) (by simpa only [allows] using allowed)
        (by simpa only [unwind] using ok) rfl
    | zero =>
      cases q <;> simp only [unwind,Except.ok.injEq] at ok
      case head => contradiction
      all_goals
        subst dest
        cases leave <;> simp only [allows,List.getElem?_cons_zero,targets,Bool.false_eq_true,
          ite_false,ite_true,decide_eq_true_eq] at allowed
        · exact ⟨_,.loop allowed safe head body back tail⟩
        · exact ⟨_,weaken tail allowed⟩

#print axioms redirect

def Resumes (p : Program) (sites : List Site) (f : Func) (b : Budget)
    (c : Config Window) (s : State) (fr : Raw.Frame Window) (depth : Nat) : Prop :=
  ∀ n z t, Live machine engine p f b n c s z t → t.saved.length = depth →
    (∀ r y a, r < n → Live machine engine p f b r c s y a → a.saved.length ≠ depth) →
      Here p sites fr.fid t.live.store fr.stack

def Saved (p : Program) (sites : List Site) (f : Func) (b : Budget)
    (c : Config Window) (s : State) (frames : List (Raw.Frame Window)) : Prop :=
  ∀ pre fr tail, frames = pre ++ fr :: tail → Resumes p sites f b c s fr tail.length

def InvAt (p : Program) (sites : List Site) (f : Func) (b : Budget)
    (c : Config Window) (s : State) : Prop :=
  Here p sites c.live.fid s.live.store c.live.stack ∧ Saved p sites f b c s c.saved

variable {fr : Raw.Frame Window} {rest : List (Raw.Frame Window)}

theorem savedCons :
    Saved p sites f b c s (fr::rest) ↔
      Resumes p sites f b c s fr rest.length ∧ Saved p sites f b c s rest := by
  constructor
  · intro held
    exact ⟨held [] fr rest rfl,fun pre y tail eq =>
      held (fr::pre) y tail (by rw [eq];rfl)⟩
  · rintro ⟨head,below⟩ pre y tail eq
    cases pre with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact head
    | cons x pre => exact below pre y tail (List.cons.inj eq).2

theorem follow (held : Saved p sites f b c s c.saved) (height : c.saved.length = s.saved.length)
    (go : Go machine engine p f b c s d) :
    Saved p sites f b (step machine p b d.advice c).state d.data c.saved := by
  intro pre fr tail eq n z t path back first
  refine held pre fr tail eq (n+1) z t (.more go path) back ?_
  intro r y a lt run
  cases run with
  | here => simp [eq] at height; omega
  | more initial prior =>
    have same := Except.ok.inj (initial.1.symm.trans go.1)
    subst_vars
    exact first _ _ _ (Nat.lt_of_succ_lt_succ lt) prior

#print axioms weaken
#print axioms started
#print axioms entered
#print axioms follow
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
