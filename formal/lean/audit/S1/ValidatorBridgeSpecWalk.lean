import DataGoalWide

/-! Every node visited by build::visit_spec in the Core syntax decoded
    by Schema. Preserve the order of constructor arguments, match arms,
    the two bounds of each binder and the body after those binders. -/
namespace Makoto.S1.ValidatorBridge.Syntax
open Schema Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

mutual
def nodes : Spec → List Spec
  | ⟨k,t,s⟩ => ⟨k,t,s⟩ :: match k with
    | .Local _ | .Bound _ | .SelfValue | .Result | .Int _ | .Bool _ | .Unit | .IntMin _ | .IntMax _
    | .SeqEmpty | .None | .MapEmpty | .SetEmpty => []
    | .Old a | .Lift a | .Coerce a | .Not a | .Neg a | .Field a _ | .View a | .SeqLen a
    | .Repeat a _ | .Some a | .MapDom a | .SetLen a | .Tag a | .Capacity a => nodes a
    | .Binary _ a b | .SeqIndex a b | .SeqPush a b | .SeqConcat a b | .MapRemove a b | .MapGet a b
    | .SetInsert a b | .SetRemove a b | .SetContains a b => nodes a ++ nodes b
    | .SeqUpdate a b c | .SeqSubrange a b c | .If a b c | .MapInsert a b c => nodes a ++ nodes b ++ nodes c
    | .Machine _ _ xs | .SeqLit xs | .Call _ xs | .Struct _ xs | .Array xs | .Variant _ _ xs => many xs
    | .Match a xs => nodes a ++ arms xs
    | .Let b v a => bounds b ++ nodes v ++ nodes a
    | .Forall bs a | .Exists bs a => ranges bs ++ nodes a

def many : List Spec → List Spec
  | [] => []
  | x::xs => nodes x ++ many xs

def arms : List SpecArm → List Spec
  | [] => []
  | ⟨_,body⟩::as => nodes body ++ arms as

def bounds : Binder → List Spec
  | ⟨_,_,_,none⟩ => []
  | ⟨_,_,_,some (lo,hi)⟩ => nodes lo ++ nodes hi

def ranges : List Binder → List Spec
  | [] => []
  | b::bs => bounds b ++ ranges bs
end

variable (p : SpecKind → Ty → Bool)

mutual
/-- Searching the visited nodes agrees for every Boolean observation
    on expression heads and types with the existing goal visitor. -/
theorem anyNode : ∀ x : Spec, (nodes x).any (fun e => p e.kind e.ty) = some' p x
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.SelfValue,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩
  | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩ | ⟨.SeqEmpty,_,_⟩
  | ⟨.None,_,_⟩ | ⟨.MapEmpty,_,_⟩ | ⟨.SetEmpty,_,_⟩ => by
    simp only [nodes,List.any_cons,some',List.any_nil]
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Coerce a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩
  | ⟨.Field a _,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Repeat a _,_,_⟩ | ⟨.Some a,_,_⟩
  | ⟨.MapDom a,_,_⟩ | ⟨.SetLen a,_,_⟩ | ⟨.Tag a,_,_⟩ | ⟨.Capacity a,_,_⟩ => by
    simp only [nodes,List.any_cons,some',anyNode a]
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqIndex a b,_,_⟩ | ⟨.SeqPush a b,_,_⟩ | ⟨.SeqConcat a b,_,_⟩
  | ⟨.MapRemove a b,_,_⟩ | ⟨.MapGet a b,_,_⟩ | ⟨.SetInsert a b,_,_⟩ | ⟨.SetRemove a b,_,_⟩
  | ⟨.SetContains a b,_,_⟩ => by
    simp only [nodes,List.any_cons,List.any_append,some',anyNode a,anyNode b]
  | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ | ⟨.If a b c,_,_⟩ | ⟨.MapInsert a b c,_,_⟩ => by
    simp only [nodes,List.any_cons,List.any_append,some',anyNode a,anyNode b,anyNode c]
  | ⟨.Machine _ _ xs,_,_⟩ | ⟨.SeqLit xs,_,_⟩ | ⟨.Call _ xs,_,_⟩ | ⟨.Struct _ xs,_,_⟩
  | ⟨.Array xs,_,_⟩ | ⟨.Variant _ _ xs,_,_⟩ => by
    simp only [nodes,List.any_cons,some',anyMany xs]
  | ⟨.Match a xs,_,_⟩ => by
    simp only [nodes,List.any_cons,List.any_append,some',anyNode a,anyArms xs]
  | ⟨.Let b v a,_,_⟩ => by
    simp only [nodes,List.any_cons,List.any_append,some',anyBounds b,anyNode v,anyNode a]
  | ⟨.Forall bs a,_,_⟩ | ⟨.Exists bs a,_,_⟩ => by
    simp only [nodes,List.any_cons,List.any_append,some',anyRanges bs,anyNode a]

theorem anyMany : ∀ xs : List Spec, (many xs).any (fun e => p e.kind e.ty) = somes p xs
  | [] => by simp [many,somes]
  | x::xs => by simp only [many,List.any_append,somes,anyNode x,anyMany xs]

theorem anyArms : ∀ as : List SpecArm, (arms as).any (fun e => p e.kind e.ty) = someArms p as
  | [] => by simp [arms,someArms]
  | ⟨_,a⟩::as => by simp only [arms,List.any_append,someArms,anyNode a,anyArms as]

theorem anyBounds : ∀ b : Binder, (bounds b).any (fun e => p e.kind e.ty) = someBinder p b
  | ⟨_,_,_,none⟩ => by simp [bounds,someBinder]
  | ⟨_,_,_,some (a,b)⟩ => by simp only [bounds,List.any_append,someBinder,anyNode a,anyNode b]

theorem anyRanges : ∀ bs : List Binder, (ranges bs).any (fun e => p e.kind e.ty) = someBinders p bs
  | [] => by simp [ranges,someBinders]
  | b::bs => by simp only [ranges,List.any_append,someBinders,anyBounds b,anyRanges bs]
end

theorem found (s : Spec) : some' p s = true ↔ ∃ x ∈ nodes s, p x.kind x.ty = true := by
  rw [← anyNode,List.any_eq_true]

#print axioms anyNode
#print axioms found
end Makoto.S1.ValidatorBridge.Syntax
