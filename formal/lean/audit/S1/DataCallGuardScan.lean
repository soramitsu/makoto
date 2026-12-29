import DataCallGuardEmit

/-! Visit all residual blocks of a selected step. A failed translation
    or insufficient traversal depth fails the whole scan. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open Scan (declarations questions issued)

def concat (lhs rhs : Option (List Site)) : Option (List Site) := do
  let xs ← lhs
  let ys ← rhs
  return xs ++ ys

def each {α : Type} (act : α → Option (List Site)) : List α → Option (List Site)
  | [] => some []
  | x::xs => concat (act x) (each act xs)

def walk (p : Program) (fid : Nat) : Nat → Block → Option (List Site)
  | _,[] => some []
  | 0,_::_ => none
  | depth+1,x::xs =>
    let step := select p fid depth x xs
    concat (each (walk p fid depth) step.before)
      (concat (each (emit p fid step.extra) step.selected) (each (walk p fid depth) step.pending))

def scan (p : Program) (depth : Nat) : Option (List Site) :=
  each (fun g => walk p g.2 depth (g.1.body.getD [])) p.fns.zipIdx

variable [Meaning] {p : Program} {out : List Site} {fid n : Nat} {body : Block}
  {P Q R : List Site → Prop} {l r : Option (List Site)}

theorem merge (a : ∀ xs, l = some xs → Yields p P xs)
    (b : ∀ ys, r = some ys → Yields p Q ys) (finish : ∀ sites, P sites → Q sites → R sites)
    (ran : concat l r = some out) : Yields p R out := by
  simp only [concat,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ran
  obtain ⟨xs,left,ys,right,rfl⟩ := ran
  have first := a _ left
  have rest := b _ right
  constructor
  · intro sites part
    exact finish sites (first.covers _ (fun _ h => part (List.mem_append_left _ h)))
      (rest.covers _ (fun _ h => part (List.mem_append_right _ h)))
  · intro site mem
    rcases List.mem_append.mp mem with h | h
    · exact first.checked site h
    · exact rest.checked site h

theorem every {α : Type} {act : α → Option (List Site)} {xs : List α}
    {spec : α → List Site → Prop}
    (done : ∀ x ys, act x = some ys → Yields p (spec x) ys)
    (ran : each act xs = some out) :
    Yields p (fun sites => ∀ x ∈ xs, spec x sites) out := by
  induction xs generalizing out with
  | nil =>
    cases ran
    exact ⟨by simp,by simp⟩
  | cons x xs ih =>
    exact merge (done x) (fun _ ran => ih ran)
      (fun _ now later => List.forall_mem_cons.mpr ⟨now,later⟩) ran

theorem walked (decl : declarations p) (ran : walk p fid n body = some out) :
    Yields p (fun sites => Code p sites fid .plain body) out := by
  induction n generalizing out body with
  | zero =>
    cases body
    · cases ran; exact ⟨fun _ _ => .nil,by simp⟩
    · contradiction
  | succ n ih =>
    cases body with
    | nil => cases ran; exact ⟨fun _ _ => .nil,by simp⟩
    | cons x xs =>
      let step := select p fid n x xs
      have sub : ∀ blocks ys, each (walk p fid n) blocks = some ys →
          Yields p (fun sites => ∀ b ∈ blocks, Code p sites fid .plain b) ys :=
        fun _ _ more => every (spec := fun code sites => Code p sites fid .plain code)
          (fun _ _ did => ih did) more
      exact merge (sub step.before)
        (fun _ more => merge
          (fun _ made => every (spec := fun x sites => Covers p sites fid step.extra x)
            (fun _ _ done => yielded decl done) made)
          (sub step.pending) (fun _ first below => And.intro first below) more)
        (fun sites prior pair => step.sound sites prior pair.1 pair.2) ran

theorem scanned (decl : declarations p) (ran : scan p n = some out) :
    Yields p (All p) out := by
  have rows := every (spec := fun (g : Func × Nat) sites =>
    Code p sites g.2 .plain (g.1.body.getD [])) (fun _ _ did => walked decl did) ran
  refine ⟨?_,rows.checked⟩
  intro sites part i f code here body
  have ok := rows.covers sites part (f,i) (List.mem_zipIdx_iff_getElem?.mpr here)
  simpa only [body,Option.getD_some] using ok

#print axioms walked
#print axioms scanned
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
