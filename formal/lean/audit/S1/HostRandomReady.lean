import HostStep
import DataStaticOps

/-! Static preparation of an ordinary random-byte host call. A checked
    call may read the requested extent from a local or from Core. An
    oversized request need not succeed, but dispatch remains defined.
    The model does not exclude extra tickets, so their destinations
    are checked separately. -/
namespace Makoto.S1.HostLive.RandomReady
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def outputType : Schema.Ty → Bool
  | .Slice t => decide (t = .Int .U8)
  | .Array t n => decide (t = .Int .U8 ∧ n < 2^64)
  | _ => false

def output (f : Func) (st : Static.St) (j : Nat) : Bool :=
  st.ready ⟨j,[]⟩ && (f.locals[j]?).any (fun d => !d.ghost && outputType d.ty)

def scalar (f : Func) (st : Static.St) (t : IntTy) : Schema.Operand → Bool
  | .Copy l => st.ready ⟨l,[]⟩ && (f.locals[l]?).any fun d =>
    !d.ghost && decide (d.ty = .Int t)
  | .Const (.Int text u) => decide (u = t) &&
    text.toInt?.any fun z => decide (text = toString z) && Data.inRange t z
  | _ => false

def count (f : Func) (st : Static.St) := scalar f st .Usize

def check (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Bool
  | .Call (some dst) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] [] =>
    (p.fns[i]?).any (fun g => HostSignatures.accepts .Random g &&
        g.effects.all (fun e => f.effects.contains e)) &&
      resultSlot f dst && independent f [.Mut ⟨j,[]⟩,.Value o] dst (some j) &&
      output f st j && count f st o
  | _ => false

def ticketSafe (k : StmtKind) (s : Store) : Bool :=
  match k with
  | .Call (some dst) (.Fn _) [.Mut ⟨j,[]⟩,.Value _] [] => clear s dst (some j)
  | _ => false

variable {p : Schema.Program} {f : Func} {st : Static.St} {s : Store}
  {j dst i : Nat} {o : Schema.Operand} {k : StmtKind}

/-- The model permits a fresh empty temporary or an old i64 result. -/
theorem destination (model : Static.Models p f st s) (ok : resultSlot f dst = true) :
    available s dst = true := by
  unfold resultSlot at ok
  split at ok <;> try contradiction
  rename_i d decl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have lt : dst < s.locals.length := by
    rw [model.size]
    exact (List.getElem?_eq_some_iff.mp decl).choose
  obtain ⟨v,atSlot⟩ := (show ∃ v, s.locals[dst]? = some v from ⟨_,List.getElem?_eq_getElem lt⟩)
  have typed := model.typed dst _ _ atSlot decl
  rw [ok.1.1.2] at typed
  unfold available
  rw [atSlot]
  cases typed <;> rfl

private theorem byteList {xs : List Full.Value}
    (all : ∀ v ∈ xs, Static.Has p false (.Int .U8) v) :
    ∃ bs : Host.Bytes, xs = bs.map fun b => number b.val .U8 := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons v vs ih =>
    obtain ⟨z,rfl,good⟩ := Static.isNumber (all v (by simp))
    have bounds : 0 ≤ z ∧ z < 256 := of_decide_eq_true good
    let b : Fin 256 := ⟨z.toNat,by omega⟩
    obtain ⟨bs,rest⟩ := ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
    exact ⟨b::bs,by simp [b,rest,Int.toNat_of_nonneg bounds.1]⟩

private theorem bytesOfType {ty : Schema.Ty} {v : Full.Value}
    (typed : Static.Has p false ty v) (allowed : outputType ty = true) :
    ∃ bs : Host.Bytes, v = encode bs ∧ bs.length < 2^64 ∧
      (ty = .Slice (.Int .U8) ∨ ty = .Array (.Int .U8) bs.length) := by
  cases typed <;> simp only [outputType,decide_eq_true_eq] at allowed <;> try contradiction
  case array all =>
    obtain ⟨rfl,bound⟩ := allowed
    obtain ⟨bs,rfl⟩ := byteList all
    rw [List.length_map] at bound
    exact ⟨bs,rfl,bound,.inr (by rw [List.length_map])⟩
  case slice bound all =>
    subst_vars
    obtain ⟨bs,rfl⟩ := byteList all
    rw [List.length_map] at bound
    exact ⟨bs,rfl,bound,.inl rfl⟩

theorem whole (model : Static.Models p f st s) (ok : output f st j = true) :
    ∃ bs, ByteLocal f s j bs := by
  simp only [output,Bool.and_eq_true,Option.any_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨ready,d,decl,ghost,allowed⟩ := ok
  obtain ⟨v,found,_,typed⟩ := Static.fromRoot model decl ready
  obtain ⟨bs,rfl,bound,ty⟩ := bytesOfType typed allowed
  exact ⟨bs,found,bound,d,decl,ghost,ty⟩

/- These expressions are definitionally the scalar branches of readArg.
   The equalities are checked by reduction at each use. -/
private def rawInt : Full.Value → Option (IntTy × Int)
  | .node (.number z t) [] => do
    guard (Data.inRange t z)
    return (t,z)
  | _ => none

private def copied (f : Func) (s : Store) (l : Nat) : Option Actual := do
  let (t,z) ← (do
    let d ← f.locals[l]?
    let x ← s.locals[l]?
    let (t,z) ← rawInt x
    guard (d.ghost = false ∧ d.ty = .Int t)
    return (t,z))
  return .scalar t z

private def literal (t : IntTy) (text : String) : Option Actual := do
  let (t,z) ← (do
    let z ← text.toInt?
    guard (text = toString z ∧ Data.inRange t z = true)
    return (t,z))
  return .scalar t z

theorem scalarReady {t : IntTy} (model : Static.Models p f st s) (ok : scalar f st t o = true) :
    ∃ z, readArg p f s (.Value o) = some (.scalar t z) := by
  unfold scalar at ok
  split at ok <;> try contradiction
  · rename_i l
    simp only [Bool.and_eq_true,Option.any_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨ready,d,decl,ghost,ty⟩ := ok
    obtain ⟨v,found,_,typed⟩ := Static.fromRoot model decl ready
    rw [ty] at typed
    obtain ⟨z,rfl,good⟩ := Static.isNumber typed
    refine ⟨z,?_⟩
    change copied f s l = _
    simp [copied,rawInt,decl,found,number,good,ty,ghost,guard]
  · rename_i text u
    simp only [Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨same,z,parsed,canonical,good⟩ := ok
    subst u
    refine ⟨z,?_⟩
    change literal t text = _
    simp only [literal,parsed,Option.bind_eq_bind,Option.bind_some]
    simp [guard,canonical,good]

theorem extent (model : Static.Models p f st s) (ok : count f st o = true) :
    ∃ z, readArg p f s (.Value o) = some (.scalar .Usize z) :=
  scalarReady model ok

theorem prepareCall
    (ok : check p f st (.Call (some dst) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] []) = true)
    (model : Static.Models p f st s) (tickets : clear s dst (some j) = true) :
    ∃ bs z, prepare p f s (.Call (some dst) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] []) =
      some ⟨.Random,dst,i,[.buffer j bs,.scalar .Usize z],some j,bs⟩ := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨g,decl,sig,fx⟩,slot⟩,apart⟩,buf⟩,how⟩ := ok
  obtain ⟨bs,bytes⟩ := whole model buf
  obtain ⟨z,read⟩ := extent model how
  have layout : ([Actual.buffer j bs,.scalar .Usize z].map Actual.param) =
      HostSignatures.params .Random := rfl
  refine ⟨bs,z,?_⟩
  simp only [prepare,inspect,decl,HostDispatch.acceptsMetadata sig,Option.bind_eq_bind,
    Option.bind_some,List.mapM_cons,List.mapM_nil,readWhole bytes p,read]
  have selected : selectOutput [.buffer j bs,.scalar .Usize z] = some (some j,bs) := rfl
  simp only [sig,fx,slot,destination model slot,layout,selected,apart,tickets,Bool.true_and,
    guard,if_true,Option.pure_def,Option.bind_some]

theorem prepareOfCheck (ok : check p f st k = true) (model : Static.Models p f st s)
    (tickets : ticketSafe k s = true) :
    ∃ a, prepare p f s k = some a ∧ a.op = .Random := by
  unfold check at ok
  split at ok <;> try contradiction
  obtain ⟨bs,z,done⟩ := prepareCall ok model tickets
  exact ⟨_,done,rfl⟩

theorem progress (ok : check p f st k = true) (model : Static.Models p f st s)
    (tickets : ticketSafe k s = true) (obs : Host.Observe Inputs) (w : Effects.World) :
    ∃ r out u, step p f k obs s w r = some (out,u) := by
  obtain ⟨_,ready,_⟩ := prepareOfCheck ok model tickets
  exact HostLive.progress ready obs w

#print axioms scalarReady
#print axioms prepareCall
#print axioms prepareOfCheck
#print axioms progress
end Makoto.S1.HostLive.RandomReady
