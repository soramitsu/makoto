import ValidatorBridgeVisitor

/-! The second E0910 graph. Each vertex is an entry of Program.lemmas.
    The visitor follows nested proof steps, independent of the traversal
    over executable statements. The graph permits direct recursion. -/
namespace Makoto.S1.ValidatorBridge.Visitor.Ghost
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3200000

def steps : Walker GhostStmt GhostArm where
  call := fun x => match x.kind with
    | .LemmaCall i _ => some i
    | _ => none
  children := fun x => match x.kind with
    | .AssertBy _ proof | .AssertForall _ _ _ proof => [.block proof]
    | .If _ yes no => [.block yes,.block no]
    | .Match _ arms => [.arms arms]
    | _ => []
  nested := GhostArm.steps

mutual
def invoked : GhostStmt → List Nat
  | ⟨.LemmaCall i _,_,_⟩ => [i]
  | ⟨.AssertBy _ xs,_,_⟩ | ⟨.AssertForall _ _ _ xs,_,_⟩ => calls xs
  | ⟨.If _ yes no,_,_⟩ => calls yes ++ calls no
  | ⟨.Match _ cases,_,_⟩ => alternatives cases
  | _ => []

def calls : List GhostStmt → List Nat
  | [] => []
  | x::xs => invoked x ++ calls xs

def alternatives : List GhostArm → List Nat
  | [] => []
  | ⟨_,xs⟩::as => calls xs ++ alternatives as
end

mutual
def children : GhostStmt → Nat
  | ⟨.AssertBy _ xs,_,_⟩ | ⟨.AssertForall _ _ _ xs,_,_⟩ => cost xs
  | ⟨.If _ yes no,_,_⟩ => cost yes + cost no
  | ⟨.Match _ cases,_,_⟩ => armCost cases
  | _ => 0

def cost : List GhostStmt → Nat
  | [] => 1
  | x::xs => children x + cost xs + 1

def armCost : List GhostArm → Nat
  | [] => 1
  | ⟨_,xs⟩::as => cost xs + armCost as + 1
end

abbrev Work := List (Task GhostStmt GhostArm)

mutual
theorem visit : ∀ (x : GhostStmt) (seen : List Nat) (tail : Work),
    run steps (children x) ⟨remember seen (steps.call x),steps.children x ++ tail⟩ =
      ⟨collect seen (invoked x),tail⟩
  | ⟨.AssertBy _ xs,_,_⟩,seen,tail | ⟨.AssertForall _ _ _ xs,_,_⟩,seen,tail => by
    rw [children,invoked]
    exact block xs seen tail
  | ⟨.If _ a b,_,_⟩,seen,tail => by
    rw [children,seq,invoked]
    change run steps (cost b) (run steps (cost a) ⟨seen,.block a:: .block b::tail⟩) = _
    rw [block,block]
    simp [collect,List.foldl_append]
  | ⟨.Match _ as,_,_⟩,seen,tail => by
    rw [children,invoked]
    exact arms as seen tail
  | ⟨.Assert ..,_,_⟩,_,_ | ⟨.Assume ..,_,_⟩,_,_ | ⟨.Let ..,_,_⟩,_,_
  | ⟨.LemmaCall ..,_,_⟩,_,_ => by simp [children,run,invoked,collect,remember,steps]

theorem block : ∀ (xs : List GhostStmt) (seen : List Nat) (tail : Work),
    run steps (cost xs) ⟨seen,.block xs::tail⟩ = ⟨collect seen (calls xs),tail⟩
  | [],_,_ => by simp [cost,run,step,calls,collect]
  | x::xs,seen,tail => by
    rw [cost,run,step,seq,visit,block,calls]
    simp [collect,List.foldl_append]

theorem arms : ∀ (as : List GhostArm) (seen : List Nat) (tail : Work),
    run steps (armCost as) ⟨seen,.arms as::tail⟩ = ⟨collect seen (alternatives as),tail⟩
  | [],_,_ => by simp [run,armCost,step,alternatives,collect]
  | ⟨_,xs⟩::rest,seen,tail => by
    rw [armCost,run,step,seq]
    change run steps _ (run steps _ ⟨seen,.block xs:: .arms rest::tail⟩) = _
    rw [block,arms,alternatives]
    simp [collect,List.foldl_append]
end

def row (l : Lemma) : List Nat := match l.body with
  | none => []
  | some body => (run steps (cost body) ⟨[],[.block body]⟩).seen.reverse

def table (p : Schema.Program) : Graph := p.lemmas.map row

variable {p : Schema.Program} {i j : Nat} {l : Lemma} {xs : List GhostStmt}

theorem exactRow (body : l.body = some xs) :
    row l = (calls xs).eraseDups.mergeSort fun a b => decide (b ≤ a) := by
  simp only [row,body,block]
  exact pop _

theorem edge_iff (decl : p.lemmas[i]? = some l) (body : l.body = some xs) :
    j ∈ outgoing (table p) i ↔ j ∈ calls xs ∧ j ≠ i := by
  simp [outgoing,table,List.getD,List.getElem?_map,decl,exactRow body,List.mem_eraseDups]

def Descends (p : Schema.Program) (level : Nat → Nat) : Prop :=
  ∀ i l xs, p.lemmas[i]? = some l → l.body = some xs →
    ∀ j ∈ calls xs, j = i ∨ level j < level i

theorem accepted_iff :
    Stack.Run (table p) (Stack.start (table p)) .success ↔ ∃ level, Descends p level := by
  rw [Stack.success_iff,order_iff]
  constructor
  · rintro ⟨level,lt⟩
    refine ⟨level,?_⟩
    intro i l xs decl body j hit
    by_cases self : j = i
    · exact .inl self
    have hi : i < (table p).length := by
      simpa [table] using (List.getElem?_eq_some_iff.mp decl).choose
    exact .inr (lt i hi j ((edge_iff decl body).mpr ⟨hit,self⟩))
  · rintro ⟨level,lt⟩
    refine ⟨level,?_⟩
    intro i hi j edge
    have inside : i < p.lemmas.length := by simpa [table] using hi
    have decl := List.getElem?_eq_getElem inside
    cases body : p.lemmas[i].body with
    | none => simp [table,outgoing,List.getD,decl,row,body] at edge
    | some xs =>
      obtain ⟨hit,ne⟩ := (edge_iff decl body).mp edge
      exact (lt _ _ _ decl body j hit).resolve_left ne

/-- Only the first two call_graphs traversals are considered here.
    Specifications and refinement predicates use different dependencies. -/
def accepted (p : Schema.Program) : Prop :=
  Stack.Run (Visitor.table p) (Stack.start (Visitor.table p)) .success ∧
  Stack.Run (table p) (Stack.start (table p)) .success

theorem both : accepted p ↔ (∃ level, ValidatorBridge.Descends p level) ∧ (∃ level, Descends p level) := by
  rw [accepted,Visitor.accepted_iff,accepted_iff]

#print axioms block
#print axioms exactRow
#print axioms edge_iff
#print axioms accepted_iff
#print axioms both
end Makoto.S1.ValidatorBridge.Visitor.Ghost
