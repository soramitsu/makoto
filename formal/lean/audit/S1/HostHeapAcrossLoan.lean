import HostHeapAcrossEntry
import HostHeapSeriesGoals

/-! Read the original, typed length equality for an exclusive slice.
    Relate the actual written-back store to the entry arguments. Both
    values must be arrays since logical projection erases box wrappers. -/
namespace Makoto.S1.HostReserve.StaticBox.Across
open Schema Raw Full HostLive HostBox Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def sameLength (f : Func) (c : Clause) : Bool :=
  match c.prop with
  | ⟨.Binary .Eq
        ⟨.SeqLen ⟨.View ⟨.Local j,.Slice t,_⟩,.Seq a,_⟩,.MathInt,_⟩
        ⟨.SeqLen ⟨.View ⟨.Old ⟨.Local k,.Slice u,_⟩,.Slice v,_⟩,.Seq b,_⟩,.MathInt,_⟩,
        .Bool,_⟩ =>
      decide (j = k ∧ t = u ∧ t = v ∧ a = t ∧ b = t) &&
      (f.params[j]?).any (fun q => decide (q.localId = j ∧ q.mode = .RefMut)) &&
      (f.locals[j]?).any (fun d => decide (d.ty = .Slice t))
  | _ => false

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {m : Calls.State}

private theorem lengthOfImage {v : Full.Value} {t : Schema.Ty} (ok : Static.Has p false (.Slice t) v) :
    (image v).children.length = v.children.length := by
  cases ok with
  | gap h => contradiction
  | slice => simp [image,Full.Value.children]

theorem projected {j : Nat} {d : LocalDecl} {t : Schema.Ty} {q : Param}
    (good : Static.Admissible p f args) (lengths : StaticFlow.Origin.lengths ⟨f,args⟩ p m)
    (intact : ∀ k ∈ Calls.mutsOf f, Calls.intact p f m.live.store k = true)
    (atParam : f.params[j]? = some q) (param : q.mode = .RefMut)
    (decl : f.locals[j]? = some d) (ty : d.ty = .Slice t) :
    (finals f (Goal.inputs args) m.live.store j).children.length =
      (Goal.inputs args j).children.length := by
  have loan : j ∈ Calls.mutsOf f := Calls.modeMem.mpr (by simp [Calls.modeOf,atParam,param])
  have mode : exclusive f j = true := by simp [exclusive,atParam,param]
  have found : j < args.length := by
    rw [good.count]
    exact (List.getElem?_eq_some_iff.mp atParam).choose
  have start := List.getElem?_eq_getElem found
  have before := Static.fitsHas (good.typed j _ _ start decl)
  rw [ty] at before
  obtain ⟨v,here,size⟩ := lengths j loan d decl (by rw [ty]; rfl)
  have complete := intact j loan
  simp only [Calls.intact,here,decl,ty,Option.any_some,Bool.and_eq_true] at complete
  have after := Static.fitsHas complete.2
  simp only [Calls.sizes,start,Option.map_some,Option.getD_some] at size
  simp only [finals,mode,ite_true,Goal.slot,here,Goal.inputs,start,Option.map_some,Option.getD_some,
    lengthOfImage before,lengthOfImage after,size]

theorem loanPost [Meaning] {v : Full.Value}
    (good : Static.Admissible p f args) (lengths : StaticFlow.Origin.lengths ⟨f,args⟩ p m)
    (intact : ∀ k ∈ Calls.mutsOf f, Calls.intact p f m.live.store k = true)
    (claims : f.ensures.all (sameLength f) = true) :
    Goal.Promises p f args m.live.store v := by
  intro c mem
  have claim := List.all_eq_true.mp claims c mem
  unfold sameLength at claim
  split at claim <;> try contradiction
  rename_i parsed
  rw [parsed]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at claim
  obtain ⟨⟨⟨rfl,_,_,_,_⟩,q,atParam,_,mode⟩,d,decl,ty⟩ := claim
  have len := projected good lengths intact atParam mode decl ty
  have scalar : isBool p .MathInt = false := rfl
  simp [mean,meanBinary,scalar,judgedYes,len]

#print axioms projected
#print axioms loanPost

end Makoto.S1.HostReserve.StaticBox.Across
