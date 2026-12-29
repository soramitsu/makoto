import DataCallPlaces

/-! A checked loan supplies real values for its index and range locals.
    The proof follows the actual static tickets, including those on the
    path leading to a range, without requiring that the referent be read. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Present (s : Store) (d : Nat) : Prop := ∃ i, s.nat d = some i

def Observed (s : Store) : Proj → Prop
  | .Index d => Present s d
  | .Range lo hi => Present s lo ∧ Present s hi
  | _ => True

def Visible (s : Store) (path : List Proj) : Prop := ∀ z ∈ path, Observed s z

variable {p : Program} {f g : Func} {s : Store} {st u v : St} {q : Place} {ty t : Ty}
    {path pre : List Proj} {root : Nat} {n : Option Nat}

theorem tracked (m : Models p f st s) {z : Proj} (inTable : (z,q,n) ∈ st.index) :
    Observed s z := by
  obtain ⟨_,_,_,proof,_⟩ := m.index _ _ _ inTable
  cases z <;> try trivial
  case Index =>
    obtain ⟨_,read,_⟩ := proof
    exact ⟨_,read⟩
  case Range =>
    obtain ⟨_,_,low,high,_⟩ := proof
    exact ⟨⟨_,low⟩,⟨_,high⟩⟩

theorem along (m : Models p f st s)
    (types : follow p (st.proves root) pre ty path = some t) : Visible s path := by
  fun_induction follow p (st.proves root) pre ty path
  case case1 => simp [Visible]
  case case3 ih => simpa [Visible,Observed] using ih types
  case case4 | case7 => contradiction
  all_goals
    rename_i ih
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at types
    simp only [Visible,List.forall_mem_cons,Observed,true_and]
  case case2 => obtain ⟨_,_,_,_,types⟩ := types; exact ih _ types
  case case5 =>
    obtain ⟨⟨_,_⟩,_,_,check,types⟩ := types
    refine ⟨?_,ih _ types⟩
    simp only [St.proves,List.contains_iff_mem] at check
    exact tracked m check
  case case6 => obtain ⟨_,_,_,_,_,_,types⟩ := types; exact ih _ types

theorem checked (m : Models p f st s) (types : Static.place p f st q = some t) :
    Visible s q.proj := by
  simp only [Static.place,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
  obtain ⟨_,_,types⟩ := types
  exact along m types

theorem spotted (m : Models p f st s) (types : spot p f st q = some ty) :
    Visible s q.proj := by
  unfold spot at types
  split at types
  · exact checked m types
  · rename_i base lo hi cut
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Prod.exists] at types
    obtain ⟨_,front,_,_,_,_,proof,_⟩ := types
    simp only [St.proves,List.contains_iff_mem] at proof
    rw [cutEq cut]
    intro z inside
    rcases List.mem_append.mp inside with left | right
    · exact checked m front z left
    · obtain rfl := List.mem_singleton.mp right
      exact tracked m proof

variable {constants : Bool} {k : Nat} {xs : List (Nat × Place × Ty)} {mode : ParamMode}
  {args : List Arg} {a : Arg} {ps : List Param}

theorem used (m : Models p f st s)
    (ok : lendAtWith p f st constants u k mode ty a = some (xs,v)) :
    ∀ x ∈ uses a, Visible s x.1.proj := by
  cases a with
  | Value op => cases op <;> simp [uses,Visible]
  | Scratch | Const => simp [uses]
  | Shared | Mut =>
    simp only [lendAtWith,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,found,_⟩ := ok
    simpa [uses] using spotted m found

theorem lent (m : Models p f st s)
    (ok : lendManyWith p f g st constants u k ps args = some (xs,v)) :
    ∀ x ∈ args.flatMap uses, Visible s x.1.proj := by
  induction ps generalizing u k args xs with
  | nil =>
    cases args with
    | nil => simp
    | cons => contradiction
  | cons q ps ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      simp only [lendManyWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨_,_,_,_,one,_,_,tail,_,rfl⟩ := ok
      intro x inside
      rw [List.flatMap_cons] at inside
      exact (List.mem_append.mp inside).elim (used m one x) (ih tail x)

/-- Only the operands of this specific claim are needed by its row. -/
def Inputs (s : Store) : Claim → Prop
  | .differ i j => Present s i ∧ Present s j
  | .outside i lo hi => Present s i ∧ Present s lo ∧ Present s hi
  | .between a b c d => (Present s a ∧ Present s b) ∧ (Present s c ∧ Present s d)

theorem forkInputs {a b : List Proj} {c : Claim} (left : Visible s a) (right : Visible s b)
    (which : fork a b = some (some c)) : Inputs s c := by
  fun_induction fork a b
  case case2 | case4 | case10 | case12 => cases which
  all_goals simp only [Visible,List.forall_mem_cons] at left right
  case case1 ih | case3 ih | case5 ih | case6 ih => exact ih left.2 right.2 which
  case case7 | case8 | case11 => cases which; exact ⟨left.1,right.1⟩
  case case9 => cases which; exact ⟨right.1,left.1⟩

def Ready (s : Store) (args : List Arg) : Prop := ∀ c ∈ duties args, Inputs s c

theorem ready (m : Models p f st s)
    (rule : placesWith constants p f st g args = some u) : Ready s args := by
  simp only [placesWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at rule
  obtain ⟨_,_,_,_,ok,_⟩ := rule
  have visible := lent m ok
  have all : (args.flatMap uses).Pairwise fun x y =>
      Visible s x.1.proj ∧ Visible s y.1.proj := by
    generalize args.flatMap uses = ls at visible ⊢
    induction ls with
    | nil => exact .nil
    | cons a ls ih =>
      simp only [List.forall_mem_cons] at visible
      exact .cons (fun x i => ⟨visible.1,visible.2 x i⟩) (ih visible.2)
  intro c inside
  obtain ⟨⟨x,y⟩,both,which⟩ := List.mem_filterMap.mp inside
  obtain ⟨left,right⟩ := pairsAll.mpr all _ both
  dsimp only at which
  split at which <;> try contradiction
  cases part : fork x.1.proj y.1.proj with
  | none => rw [part] at which; contradiction
  | some row =>
    rw [part] at which
    change row = some c at which
    exact forkInputs left right (which ▸ part)

#print axioms spotted
#print axioms ready
end Makoto.S1.Raw.Full.Calls.Separation.Local
