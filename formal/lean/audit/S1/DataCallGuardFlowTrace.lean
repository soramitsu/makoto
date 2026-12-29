import DataCallGuardFlowPaid

/-! Every continuing prefix of the actual machine supplies the facts
    required at the next instruction, without a path witness from the
    producer. The running premise excludes exhausted budgets. -/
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

theorem advance (all : All p sites) (prior : InvAt p sites f b c s)
    (both : Synced b c s) (go : Go machine engine p f b c s d) :
    InvAt p sites f b (step machine p b d.advice c).state d.data := by
  obtain ⟨⟨pairs,mark,valid,flag,_,stack⟩,held⟩ := prior
  have saved := follow held both.1 go
  have height := (synced both go).1
  revert saved height
  have ok := go.1
  have ran := go.2.2.1
  match top : c.live.stack with
  | [] => rw [top] at ok; contradiction
  | .block w::sp =>
    rw [top] at stack
    cases stack with
    | block enough code tail =>
      have active := subset enough valid
      simp only [step,top,dispatch] at ran ⊢
      simp only [top,effectAt] at ok
      cases found : machine.fetch w with
      | none =>
        have empty : machine.rest w = [] := by
          have view := machine.current w
          rw [found] at view
          cases hh : machine.rest w <;> simp_all [uncons]
        rw [empty] at code
        rw [found] at ok
        cases ok
        cases code
        exact fun saved _ => ⟨⟨_,none,active,trivial,_,tail⟩,saved⟩
      | some pair =>
        obtain ⟨x,next⟩ := pair
        rw [found] at ran ok
        rw [fetched found] at code
        simp only [fetch] at ran ⊢
        split at ran
        · contradiction
        · rename_i wait
          rw [if_neg wait]
          split at ran
          · contradiction
          · rename_i ticks
            rw [if_neg ticks]
            exact paid all code active flag tail both.1 ok ran
  | .loop l phase first::sp =>
    rw [top] at stack ok
    simp only [step,top,dispatch] at ran ⊢
    cases stack with
    | @loop _ _ stable test last _ _ _ _ enough safe head body back tail =>
      have active := subset enough valid
      cases phase <;> simp only [effectAt] at ok
      case top =>
        cases ok
        simp only [phaseStep] at ran ⊢
        split at ran
        · contradiction
        · rename_i room
          rw [if_neg room]
          exact fun saved _ => ⟨⟨_,none,active,trivial,_,started head
            (.loop (q := .head) (fun _ h => h) safe head body back tail)⟩,saved⟩
      case head =>
        have kept : Facts.Valid d.data.live.store test :=
            fun q hit => tested (active q hit) safe ok
        simp only [phaseStep] at ran ⊢
        split at ran
        · contradiction
        · rename_i pass
          rw [if_neg pass]
          split
          · exact fun saved _ => ⟨⟨_,none,kept,trivial,_,started body
              (.loop (q := .body) (fun _ h => h) safe head body back tail)⟩,saved⟩
          · exact fun saved _ => ⟨⟨_,none,kept,trivial,_,tail⟩,saved⟩
      case body =>
        cases ok
        exact fun saved _ => ⟨⟨_,none,active,trivial,_,.loop back safe head body back tail⟩,saved⟩

theorem trace {args : List Value} {input : Oracle} (all : All p sites)
    (begins : Begins p fid args b f c m)
    (path : Live machine engine p f b n c (boot f fid m b input) z s) :
    InvAt p sites f b z s := by
  have sync : Synced b c (boot f fid m b input) := bootSynced (input := input) begins.1 begins.2.2.1
  have first := begins.2.2.1
  have start : InvAt p sites f b c (boot f fid m b input) := by
    simp only [beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at first
    obtain ⟨g,here,code,body,rfl⟩ := first
    obtain ⟨_,ok⟩ := all _ _ _ here body
    exact ⟨entered ok,by simp [Saved]⟩
  suffices ∀ {t c}, Live machine engine p f b n c t z s → InvAt p sites f b c t →
      Synced b c t → InvAt p sites f b z s from this path start sync
  clear path
  intro t r run inv both
  induction run with
  | here => exact inv
  | more go _ ih => exact ih (advance all inv both go) (synced both go)

#print axioms advance
#print axioms trace
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
