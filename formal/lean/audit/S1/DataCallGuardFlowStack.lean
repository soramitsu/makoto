import DataCallGuardFlow

/-! Track the required facts on suspended blocks separately from
    the facts used in the selected arm. A pending test is local to
    one block and cannot leak to the enclosing continuation. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {s t : State} {d e : Change} {i j k h n : Nat}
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

inductive Stack (p : Program) (sites : List Site) (fid : Nat) :
    Pairs → Mark → Spine Window → Prop where
  | nil {u : Pairs} : Stack p sites fid u none []
  | block {u v out : Pairs} {flag : Mark} {w : Window} {k : Spine Window}
      (enough : v ⊆ u) (code : Code p sites fid v flag (machine.rest w) out)
      (tail : Stack p sites fid out none k) : Stack p sites fid u flag (.block w::k)
  | loop {u stable test last : Pairs} {l : Loop} {k : Spine Window} {q : Phase} {first : Bool}
      (enough : need stable test last q ⊆ u) (safe : reads l.cond = true)
      (head : Code p sites fid stable none l.head test)
      (body : Code p sites fid test none l.body last) (back : stable ⊆ last)
      (tail : Stack p sites fid test none k) : Stack p sites fid u none (.loop l q first::k)

def Here (p : Program) (sites : List Site) (fid : Nat) (m : Store) (sp : Spine Window) :=
  ∃ u flag, Facts.Valid m u ∧ Flag m flag ∧ Stack p sites fid u flag sp

theorem subset (sub : v ⊆ u) (valid : Facts.Valid m u) : Facts.Valid m v :=
  fun q mem => valid q (sub mem)

theorem weaken (stack : Stack p sites fid v mark sp) (more : v ⊆ u) :
    Stack p sites fid u mark sp := by
  cases stack with
  | nil => exact .nil
  | block ok code tail => exact .block (List.Subset.trans ok more) code tail
  | loop ok safe head body back tail => exact .loop (List.Subset.trans ok more) safe head body back tail

theorem started {code : Block}
    (ok : Code p sites fid u none code out) (tail : Stack p sites fid out none sp) :
    Stack p sites fid u none (.block (machine.start code) :: sp) := by
  apply Stack.block (v := u) (fun _ h => h) _ tail
  simpa [machine] using ok

theorem entered {code : Block} {lock : Bool}
    (ok : Code p sites fid [] none code out) :
    Here p sites fid m (start machine fid code lock).stack :=
  ⟨[],none,by intro _ h; contradiction,trivial,started ok .nil⟩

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
