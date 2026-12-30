import HostTypedMeaningAgreement
import DataGoalRun

/-! Recover the actual carrier of a projected field or option. A
    sequence is a list of mathematical integers. The view of an array
    or slice has one integer for each element of the original object. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}

def Rep (p : Schema.Program) (ty : Schema.Ty) (d : Image) : Prop :=
  match ty with
  | .Int _ | .MathInt => ∃ n, d = .int n
  | .Bool => ∃ b, d = .bool b
  | .Seq _ => ∃ xs, d = row xs
  | _ => ∃ v, Static.Has p false ty v ∧ image v = d

theorem stored (h : Static.Has p false t v) : Rep p t (image v) := by
  cases h with
  | gap bad => contradiction
  | @bit b => exact ⟨b,by simp [image,label,Image.bool]⟩
  | @number _ n _ => exact ⟨n,by simp [image,label,Image.int]⟩
  | unit => exact ⟨_,.unit,rfl⟩
  | box h => exact ⟨_,.box h,rfl⟩
  | array h => exact ⟨_,.array h,rfl⟩
  | slice n h => exact ⟨_,.slice n h,rfl⟩
  | vec n h => exact ⟨_,.vec n h,rfl⟩
  | none => exact ⟨_,.none,rfl⟩
  | some h => exact ⟨_,.some h,rfl⟩
  | record idx len all => exact ⟨_,.record idx len all,rfl⟩
  | variant idx low len all => exact ⟨_,.variant idx low len all,rfl⟩
  | refined idx inner => exact ⟨_,.refined idx inner,rfl⟩

def sourceRow (w : IntTy) : Schema.Ty → Bool
  | .Slice (.Int t) | .Array (.Int t) _ => decide (w = t)
  | _ => false

private theorem rows {vs : List Value} (all : ∀ a ∈ vs, Static.Has p false (.Int w) a) :
    ∃ xs, image (.node .array vs) = row xs ∧ xs.length = vs.length := by
  refine ⟨vs.map (fun a => (image a).num),?_,List.length_map _⟩
  simp only [image,label,Option.getD_some,row,List.map_map]
  apply congrArg (Image.node .list)
  apply List.map_congr_left
  intro a mem
  cases all a mem with
  | gap bad => contradiction
  | number => simp [image,label,Image.num,Image.int]

theorem viewed (ok : sourceRow w t = true) (valid : Rep p t d) :
    ∃ xs, d = row xs ∧ ∀ n, t = .Array (.Int w) n → xs.length = n := by
  unfold sourceRow at ok
  split at ok <;> try contradiction
  all_goals
    cases of_decide_eq_true ok
    obtain ⟨v,typed,rfl⟩ := valid
    cases typed with
    | gap bad => contradiction
    | _ =>
      rename_i all
      obtain ⟨xs,eq,size⟩ := rows all
      exact ⟨xs,eq,by intro n equal; cases equal <;> exact size⟩

def field (p : Schema.Program) (t : Schema.Ty) (i : Nat) (w : IntTy) : Bool :=
  match t with
  | .Struct _ | .Refined _ =>
    match Static.strip p 64 t with
    | .Struct j => (p.types[j]?).any fun
      | .Struct data => data.fields[i]?.any (fun f => decide (f.ty = .Int w))
      | _ => false
    | _ => false
  | _ => false

theorem projected (ok : field p t i w = true) (valid : Rep p t d) :
    ∃ n, d.children[i]? = some (.int n) ∧ Data.inRange w n = true := by
  have actual : ∃ v, Static.Has p false t v ∧ image v = d := by
    unfold field at ok
    split at ok <;> first | contradiction | exact valid
  obtain ⟨v,typed,rfl⟩ := actual
  have stripped := (Static.stripHas (n := 64)).mpr typed
  have lookup : ∃ j g f, Static.strip p 64 t = .Struct j ∧ p.types[j]? = some (.Struct g) ∧
      g.fields[i]? = some f ∧ f.ty = .Int w := by
    unfold field at ok
    split at ok <;> try contradiction
    all_goals
      split at ok <;> try contradiction
      rename_i j strip
      obtain ⟨data,found,hit⟩ := (Option.any_eq_true ..).mp ok
      split at hit <;> try contradiction
      obtain ⟨f,entry,ty⟩ := (Option.any_eq_true ..).mp hit
      exact ⟨j,_,f,strip,found,entry,of_decide_eq_true ty⟩
  obtain ⟨j,g,f,strip,found,entry,ty⟩ := lookup
  rw [strip] at stripped
  cases stripped with
  | gap bad => contradiction
  | @record _ data vs read len all =>
    cases Option.some.inj (found.symm.trans read)
    have below : i < vs.length := by
      rw [len]
      exact (List.getElem?_eq_some_iff.mp entry).choose
    have slot := List.getElem?_eq_getElem below
    have item := all i _ _ slot entry
    rw [ty] at item
    have same : (image (.node (.record j) vs)).children[i]? = some (image vs[i]) := by
      simp [image,label,slot]
    generalize vs[i] = x at item same
    cases item with
    | gap bad => contradiction
    | @number _ n range => exact ⟨n,by simpa only [image,label,Option.getD_some,List.map_nil,Image.int] using same,range⟩

theorem optionValue (valid : Rep p (.Option (.Int w)) d) :
    d = .node .none [] ∨ ∃ n, d = .node .some [.int n] ∧ Data.inRange w n = true := by
  obtain ⟨v,typed,rfl⟩ := valid
  cases typed with
  | gap bad => contradiction
  | none => exact .inl (by simp [image,label])
  | some inner =>
    cases inner with
    | gap bad => contradiction
    | @number _ n range => exact .inr ⟨n,by simp [image,label,Image.int],range⟩

#print axioms stored
#print axioms viewed
#print axioms projected
#print axioms optionValue
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
