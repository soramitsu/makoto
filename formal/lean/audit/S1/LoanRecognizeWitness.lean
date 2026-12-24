import LoanRecognize

/-! Every synthetic program is found without supplying the control tree.
The inferred representative is right-associated with explicit empty tails. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
open Control Steps
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem found (f : Fragment) :
    extract (witness f) = some ⟨normal f,width f⟩ := by
  have len : locals.slots.length = 7 := rfl
  have recovers : guess (statements f 7) = normal f := by
    simpa [guess,normal] using recover f 7 []
  simp only [extract,layout_ok,present,bind,Option.bind_some,replace,source,probe,
    update,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero,
    recovers,extent,List.length_append,List.length_replicate,len,Nat.add_sub_cancel_left]
  rfl

theorem extra_flags (n i : Nat) :
    (extra i n).map (·.isMutable) = List.replicate n false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [extra,List.replicate_succ,ih]

theorem signed (f : Fragment) : signatures (witness f) (width f) = true := by
  have result : layout (witness f) 10 = some stepLayout := rfl
  have base : (template.locals.take 7).map (·.isMutable) =
      [false,false,true,true,false,false,false] := by core_refl
  have params : template.params = [⟨0,.Value⟩,⟨1,.RefMut⟩] := by core_refl
  have hidden : template.isPublic = false := by core_refl
  have main : template.test = false := by core_refl
  have cases : template.contractCases = [] := by core_refl
  simp only [signatures,result,signature,present,replace,List.map_append,
    base,extra_flags,params,hidden,main,cases]
  rfl

theorem accepted {p : Schema.Program} {f : Fragment} {n : Nat}
    (ok : Infer.accepts p f (depth f+8) n = true) :
    Infer.accepts p (normal f) (depth (normal f)+8) n = true := by
  have size : width (normal f) = width f := by simp [normal,capacity,width]
  have cost : depth (normal f) = depth f := by simp [normal,budget,depth]
  exact Infer.exact_test.mpr (by
    obtain ⟨layout,room,code,post,step⟩ := Infer.exact_test.mp ok
    exact ⟨layout,by rw [size]; exact room,by rw [same_code,cost]; exact code,post,step⟩)

theorem all (f : Fragment) :
    recognize (witness f) = some ⟨normal f,width f⟩ :=
  (recognize_iff _ _).mpr ⟨found f, services_ok f, signed f, accepted (Infer.all_tests f)⟩

theorem every (f : Fragment) : Verified (witness f) ⟨normal f,width f⟩ :=
  sound (all f)

#print axioms all
#print axioms every
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
