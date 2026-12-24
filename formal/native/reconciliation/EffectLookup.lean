import EffectExecution
import ChainRows

/-! Select the effect theorem by the decoder index. The caller does not
    supply a program, an assumption that a pair is present, or contracts
    for unrelated call arguments. -/
namespace NiuePay.EffectLookup
open InnerHandlers InnerPaths InnerEntry InnerRealized InnerChain InnerJoin
open InnerCleanup InnerCompletion EffectExecution
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

inductive Ref where
  | prior (group : Nat)
  | value (decoderIndex page slot : Nat)

def resolve : Ref → Option (Nat × String)
  | .prior i => groups[i]?.map fun g => (g.index.val,g.target)
  | .value j i k =>
    (EffectProgram.batches[i]?.bind fun page => page[k]?).map fun x => (j,x.1)

def expected := InnerJoin.inventory.zipIdx.map fun x => some (x.2,x.1.target)

def Prior (j : Fin 3909) : Prop :=
  ∃ g ∈ groups, g.index = j ∧ Linked g

theorem selectRow (table : List Ref) (aligned : table.map resolve = expected) (j : Fin 3909) :
    Prior j ∨ ∃ p, ((decoder j).target,p) ∈ EffectProgram.batches.flatten := by
  have here : (decoder j,j.val) ∈ InnerJoin.inventory.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    exact List.getElem?_eq_getElem (by rw [InnerJoin.count]; exact j.isLt)
  have h : some (j.val,(decoder j).target) ∈ table.map resolve := by
    rw [aligned]
    exact List.mem_map.mpr ⟨_,here,rfl⟩
  obtain ⟨r,_,hr⟩ := List.mem_map.mp h
  cases r with
  | prior i =>
    left
    cases he : groups[i]? with
    | none => simp [resolve,he] at hr
    | some g =>
      have mem := List.mem_of_getElem? he
      simp only [resolve,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hr
      exact ⟨g,mem,Fin.ext hr.1,InnerChain.every g mem⟩
  | value n i k =>
    right
    cases he : (EffectProgram.batches[i]?.bind fun page => page[k]?) with
    | none => simp [resolve,he] at hr
    | some r =>
      have mem := InnerCoverage.lookupPage he
      simp only [resolve,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hr
      exact ⟨r.2,by rw [← hr.2]; exact mem⟩

variable {α β A B S T : Type} {c : Runtime α β}

/-- Require decoding only at the actual reached arguments and incoming state. -/
def Realizes (v : View c A B S T) (name : String) (p : EffectProgram.Pair)
    (args : List Scalar.Arg) (input : Store (World α)) : Prop :=
  ∀ pre post, c.state pre = input → c.flag pre = false → c.call name args pre post →
    v.decode (EffectProgram.run v.implementation p.c (v.load args pre)) = some (result c post)

theorem selected (table : List Ref) (aligned : table.map resolve = expected)
    (a : Environment α) (j : Fin 3909) (s t : Store (World α)) (i : Nat)
    (hit : run a j s true = (t,.out (.call i))) (entry : fetch a j) :
    run a j s false = (t,.out (.call i)) ∧
    ∃ (bound : i < (decoder j).count),
      (labels InnerJoin.inventory)[(decoder j).offset+i]? = some (tag (decoder j) i) ∧
      ∃ (ok : OperandSites.atCall (lookup (decoder j) ⟨i,bound⟩) a.regs),
        ∃ args e, args.length = (lookup (decoder j) ⟨i,bound⟩).program.2.length ∧
        (∀ side, OperandSites.evaluate (lookup (decoder j) ⟨i,bound⟩) a.regs ok side =
          some (.invoke args)) ∧
        InnerExitIndex.exits[(decoder j).offset+i]? = some e ∧
        (Prior j ∨ ∃ p, ((decoder j).target,p) ∈ EffectProgram.batches.flatten ∧
          ∀ {β A B S T : Type} {r : Runtime α β} (v : View r A B S T), Preserves r →
            Tracks r (decoder j).target → Realizes v (decoder j).target p args t →
            After r (Meaning v) (decoder j).target args t e) := by
  obtain ⟨path,bound,label,ok,args,len,values⟩ := InnerInvocation.arguments a j s t i hit entry
  obtain ⟨e,atExit,member,mode⟩ := InnerExitIndex.lookup _ _ label
  refine ⟨path,bound,label,ok,args,e,len,values,atExit,?_⟩
  rcases selectRow table aligned j with prior | ⟨p,mem⟩
  · exact .inl prior
  refine .inr ⟨p,mem,?_⟩
  intro β A B S T r v law graph abi pre post state clear call
  have h := resume_exact r law e member post (fun k key => by
    have active := graph _ _ _ call k (mode k key)
    rwa [clear] at active)
  refine ⟨h.1,h.2.1,?_⟩
  have decoded := abi pre post state clear call
  rw [v.decoded,EffectProgram.verified v.models _ p mem,v.loaded args pre clear,state] at decoded
  exact ⟨p,mem,by rw [h.2.2]; exact decoded⟩

#print axioms selectRow
#print axioms selected
end
end NiuePay.EffectLookup
