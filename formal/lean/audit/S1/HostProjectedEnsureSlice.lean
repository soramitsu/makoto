import HostProjectedEnsureEntry

/-! An exclusive slice retains its length when its values change.
    Interpret the generated equality on the actual caller and return slots. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

theorem size {a : Full.Value} {ty : Schema.Ty}
    (has : Static.Has p false (.Slice ty) a) :
    (Goal.image a).children.length = a.children.length := by
  cases has with
  | gap no => contradiction
  | slice => simp [Goal.image,Goal.label,Goal.Image.children,Full.Value.children]

theorem slice [Goal.Meaning] {d : LocalDecl} {ty : Schema.Ty}
    (st : State p f args t v) (pre : Goal.Within p f args)
    (exclusive : Goal.exclusive f i = true) (atSlot : f.locals[i]? = some d)
    (eq : d.ty = .Slice ty) :
    (Goal.slot t i).children.length ≤ Goal.most p ty ∧
    (Goal.image (Goal.slot t i)).children.length = (Goal.inputs args i).children.length := by
  have bound : i < args.length := by
    simp only [Goal.exclusive,Option.any_eq_true] at exclusive
    obtain ⟨_,idx,_⟩ := exclusive
    rw [st.supplied.count]
    exact (List.getElem?_eq_some_iff.mp idx).choose
  have arg := List.getElem?_eq_getElem bound
  have same := st.spans i _ d exclusive arg atSlot (by rw [eq]; rfl)
  have one := st.supplied.typed i _ d arg atSlot
  have two := st.complete i d exclusive atSlot
  rw [eq] at one two
  refine ⟨by rw [same]; exact pre i _ d _ arg atSlot eq,?_⟩
  simp only [Goal.inputs,arg,Option.map_some,Option.getD_some,size one,size two,same]

theorem next [Goal.Meaning] {d : LocalDecl} {cur : List (Option Goal.Term)}
    (st : State p f args t v) (pre : Goal.Within p f args)
    (ready : Ready p ρ σ) (read : Initial p ρ entry args)
    (exclusive : Goal.exclusive f i = true) (atSlot : f.locals[i]? = some d)
    (shape : Goal.wf p d.ty (.var (.free n d.ty)) = some ws)
    (name : ρ (.free n d.ty) = Goal.image (Goal.slot t i)) :
    let x : Goal.Var := ⟨n,d.ty,.version i 1⟩
    Ready p ρ ⟨σ.binders ++ [x],σ.facts ++ ws,cur⟩ ∧
      Edge.Satisfied p ρ (Goal.lengths entry [x]) := by
  intro x
  have typed := st.complete i d exclusive atSlot
  have fit := Goal.fitting shape (Static.widen typed) (Static.hasLive typed)
    (Goal.imageSees typed) (fun _ eq => (slice st pre exclusive atSlot eq).1)
  refine ⟨append (b := x) ready shape ?_ cur,?_⟩
  · change Goal.Fit p true d.ty (ρ (.free n d.ty))
    rw [name]; exact fit
  intro h mem
  simp only [Goal.lengths,x,List.append_nil] at mem
  split at mem
  · rename_i eq roles
    cases roles
    obtain ⟨a,idx,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
    have here : entry[i]? = some (some a) := by
      cases hit : entry[i]? with
      | none => rw [hit] at idx; contradiction
      | some w => rw [hit,Option.join_some] at idx; rw [idx]
    rw [Goal.Term.holdsEq,Goal.Term.valLen,Goal.Term.valLen,Goal.Term.valVar,
      read i a here]
    have last : ρ x.name = Goal.image (Goal.slot t i) := name
    rw [last,(slice st pre exclusive atSlot eq).2]
  contradiction

#print axioms size
#print axioms slice
#print axioms next
end Makoto.S1.HostReserve.Projected.Ensure
