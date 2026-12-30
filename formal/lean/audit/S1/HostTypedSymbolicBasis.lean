import HostTypedSymbolicBounds

/-! Split the first coordinate into zero and successor. Every
    admissible tuple is an instance of one of these two symbolic
    inputs, including calls with signed trailing arguments. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Form

def shift (a : Form) : Form := ⟨a.bias,0::a.weights⟩

def basis : Nat → List Form
  | 0 => []
  | n+1 => ⟨0,[1]⟩ :: (basis n).map shift

def coordinates (n : Nat) (b : Bool) : List Form :=
  (if b then ⟨1,[1]⟩ else Form.constant 0) :: (basis (n-1)).map shift

theorem shifted (x : Int) (xs : List Int) (f : Form) : Form.run (x::xs) (shift f) = Form.run xs f := by
  simp [Form.run,shift,dot]

theorem basis_run (xs : List Int) : (basis xs.length).map (Form.run xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have tail : ((basis as.length).map shift).map (Form.run (a::as)) = as := by
      rw [List.map_map,show Form.run (a::as) ∘ shift = Form.run as from funext (shifted a as),ih]
    rw [List.length_cons,basis,List.map_cons,tail]
    simp [Form.run,dot]

theorem covers {xs : List Int} (ok : Domain xs) :
    ∃ b data, Domain data ∧ (coordinates xs.length b).map (Form.run data) = xs := by
  cases xs with
  | nil => contradiction
  | cons a as =>
    have tail (x : Int) : ((basis as.length).map shift).map (Form.run (x::as)) = as := by
      rw [List.map_map,show Form.run (x::as) ∘ shift = Form.run as from funext (shifted x as),basis_run]
    change 0 ≤ a at ok
    by_cases h : a = 0
    · subst a
      refine ⟨false,0::as,Int.le_refl _,?_⟩
      rw [coordinates,List.length_cons,Nat.add_sub_cancel,List.map_cons,tail]
      exact congrArg (· :: as) (runConst _ _)
    refine ⟨true,(a-1)::as,(show 0 ≤ a-1 by omega),?_⟩
    rw [coordinates,List.length_cons,Nat.add_sub_cancel,List.map_cons,tail]
    congr 1
    simp [Form.run,dot]
    <;> omega

abbrev Vars := Nat → Option Form

def supplied (g : SpecFn) (args : List Form) : Vars :=
  fun i => (g.params.zip args).lookup i

def Matches (xs : List Int) (env : Vars) (v : View) :=
  ∀ {i f}, env i = some f → v.cur i = .int (Form.run xs f)

theorem lookup {xs : List Int} {args : List Form} {ids : List Nat} {i : Nat} {f : Form}
    (hit : (ids.zip args).lookup i = some f) :
    (ids.zip ((args.map (Form.run xs)).map Image.int)).lookup i = some (.int (Form.run xs f)) := by
  induction ids generalizing args with
  | nil => contradiction
  | cons j ids ih =>
    cases args with
    | nil => contradiction
    | cons a as =>
      by_cases same : i = j
      · subst j
        simp at hit
        simp [hit]
      simp only [List.zip_cons_cons,List.map_cons,List.lookup,show (i == j) = false by simpa using same] at hit ⊢
      exact ih hit

theorem supplied_matches (xs : List Int) (g : SpecFn) (args : List Form) :
    Matches xs (supplied g args) (.given g ((args.map (Form.run xs)).map Image.int)) := by
  intro i f hit
  simp only [View.given,lookup (xs := xs) (ids := g.params) (args := args) hit,Option.getD_some]

#print axioms basis_run
#print axioms covers
#print axioms supplied_matches
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
