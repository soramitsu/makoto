import ValidatorBridgePlaceWrite
import DataStaticStep

/-! Replace the Raw hole tests for a write destination and use the
    validator's clobber rule for tag facts and variable lengths. Retain
    the independent Raw checks on types, owners, mutability and index
    locals. The conclusion concerns the actual Raw assignment step. -/
namespace Makoto.S1.ValidatorBridge.Paths
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- Start from the original observations, keeping the updated
    initialization and drop state. The separate index pin checks remove
    evidence that reads a replaced slot as an index or range endpoint. -/
def refresh (before after : St) (q : Place) (elements : Bool) : St :=
  {after with
    facts := before.facts.filter fun e =>
      !mentionsIndex e.1 q.localId && retained q e.1 elements
    index := before.index.filter fun e =>
      !mentions q.localId [e.1] && !mentionsIndex e.2.1 q.localId &&
      (e.2.2.isSome || retained q e.2.1 elements)}

variable {s t : Store} {st u : St} {q r : Place} {p : Schema.Program} {f : Func}
  {d : LocalDecl} {v w new : Value} {k : Nat} {ty : Ty} {o : Operand}
  {W : List Nat → Prop} {elements : Bool} {live bare : Prop}

theorem tagAfter (model : Models p f st s) (slot : s.locals[q.localId]? = some v)
    (change : Changed s q W live bare (depth q elements) v w) (shape : elements = true → Terminal q)
    (store : s.replace q.localId w = some t) (fact : (r,k) ∈ (refresh st u q elements).facts) :
    ∃ v' pi x, t.locals[r.localId]? = some v' ∧ Walk t r.localId [] v' r.proj pi x ∧
      tagOf x = some k := by
  simp only [refresh,List.mem_filter,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at fact
  obtain ⟨prior,pin,keep⟩ := fact
  obtain ⟨root,path,y,atR,walk,tag⟩ := model.fact r k prior
  have stable := agreeAll (q := r.proj) store pin
  by_cases same : r.localId = q.localId
  · rw [same,slot] at atR
    cases atR
    rw [same] at walk
    have free := outside shape change.way same.symm keep walk
    obtain ⟨z,after,_,_,kept⟩ := observation (q := q) (r := r) change.edit walk free
    refine ⟨w,path,z,by rw [same]; exact slotEq store,?_,kept.trans tag⟩
    rw [same]
    exact carried after stable
  exact ⟨root,path,y,by rw [slotNe store same]; exact atR,carried walk stable,tag⟩

theorem lengthAfter (model : Models p f st s) (slot : s.locals[q.localId]? = some v)
    (change : Changed s q W live bare (depth q elements) v w) (shape : elements = true → Terminal q)
    (store : s.replace q.localId w = some t) {z : Proj} {size : Option Nat}
    (index : (z,r,size) ∈ (refresh st u q elements).index) :
    ∃ path n, route t r.proj = some path ∧ Marks t r.localId path n z ∧ Long t r size n := by
  simp only [refresh,List.mem_filter,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at index
  obtain ⟨prior,⟨pin,free⟩,keep⟩ := index
  refine indexKept model store prior pin free fun no n before => ?_
  subst size
  have keep : retained q r elements = true := by simpa using keep
  have stable := agreeAll (q := r.proj) store free
  by_cases same : r.localId = q.localId
  · intro root path y atR walk isRow
    have old := carried walk (fun _ h => (stable _ h).symm)
    rw [same,slotEq store] at atR
    cases atR
    rw [same] at old
    have clear := outside shape (over change) same.symm keep old
    obtain ⟨x,priorPath,kind,len,_⟩ := observation (q := q) (r := r) change.edit.symm old clear
    rw [← len]
    exact before v path x (by rw [same]; exact slot) (by rw [same]; exact priorPath) (kind ▸ isRow)
  exact longer (slotNe store same) stable before

/-- Replace only the observation fields in the preservation theorem.
    All other fields follow from the ownership and slot update. -/
theorem preserved (model : Models p f st s) (updates : Rewrites st u q live bare (depth q elements))
    (slot : s.locals[q.localId]? = some v)
    (change : Changed s q W live bare (depth q elements) v w) (shape : elements = true → Terminal q)
    (store : s.replace q.localId w = some t) (decl : f.locals[q.localId]? = some d)
    (typed : Has p true d.ty w) : Models p f (refresh st u q elements) t := by
  have next := writeModels model updates slot change store decl typed
  exact ⟨next.size,next.typed,next.full,next.none,next.clean,
    fun _ _ h => tagAfter (u := u) model slot change shape store h,
    fun _ _ _ h => lengthAfter (u := u) model slot change shape store h⟩

def writeCheck (p : Schema.Program) (f : Func) (st : St) (q : Place) (type : Ty) : Option St := do
  guard (reaches st q ∧ Static.place p f st q = some type ∧
    (st.holes.contains (q,true) ∨ plain p type))
  let updated ← st.fill q (plain p type)
  return refresh st updated q false

theorem assigned (model : Models p f st s) (ok : writeCheck p f st q ty = some u)
    (value : Has p false ty new) : ∃ t, assign s q new = some t ∧ Models p f u t := by
  simp only [writeCheck,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,⟨allowed,types,free⟩,updated,fills,rfl⟩ := ok
  obtain ⟨root,d,path,x,slot,decl,go,found,old,back⟩ := destination model types allowed
  obtain ⟨w,write⟩ := writes (new := new) (reads go)
  obtain ⟨t,store⟩ := stores (slotLt slot) w
  have none : x.owners = [] := by
    rcases free with gone|simple
    · exact model.clean q root path x (by simpa using gone) slot go
    exact freeOwners simple old
  refine ⟨t,by simp [assign,found,hasLive value,none,guard,write,store],?_⟩
  exact preserved model (filled' fills (hasLive value) (fun simple => freeOwners simple value)) slot
    (nodeChange go (locatedSingle found) write) (by simp) store decl (back new w (widen value) write)

def check (p : Schema.Program) (f : Func) (st : St) (q : Place) (o : Operand) : Option St := do
  let d ← f.locals[q.localId]?
  guard (d.isMutable ∧ f.params.length ≤ q.localId)
  let (ty,after) ← operand p f st o
  if q.proj = [] then bind p f after q.localId ty else writeCheck p f after q ty

/-- Acceptance of an entire assignment implies success of the Raw step
    and the complete model invariant for its result. -/
theorem performed (model : Models p f st s) (ok : check p f st q o = some u) :
    ∃ t, perform f s (.Assign q o) = .ok {data := t} ∧ Models p f u t := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Prod.exists] at ok
  obtain ⟨d,decl,_,⟨mutable,inScope⟩,ty,after,read,ok⟩ := ok
  obtain ⟨value,tmp,ran,typed,inner⟩ := operandOk model read
  have finish : ∃ t, assign tmp q value = some t ∧ Models p f u t := by
    split at ok
    · rename_i whole
      obtain ⟨t,_,stored,_,next⟩ := entered' inner ok typed
      have eq : q = ⟨q.localId,[]⟩ := by cases q; simp_all
      rw [← eq] at stored
      exact ⟨t,stored,next⟩
    exact assigned inner ok typed
  obtain ⟨t,stored,next⟩ := finish
  refine ⟨t,?_,next⟩
  simp [perform,decl,must,require,mutable,inScope,ran,stored,Bind.bind,Except.bind]
  rfl

#print axioms tagAfter
#print axioms lengthAfter
#print axioms preserved
#print axioms assigned
#print axioms performed
end Makoto.S1.ValidatorBridge.Paths
