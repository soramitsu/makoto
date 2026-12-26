import HostActual

/-! Read the scalar and byte arguments of host calls in the executable store.
    A range needs both checks recorded by Full.measure. The caller checks the
    callee signature, effects, permission to write and separation of arguments. -/
namespace Makoto.S1.HostLive
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 2000000

private def octet (x : Nat) : Option (Fin 256) :=
  if h : x < 256 then some ⟨x,h⟩ else none

private def byteValue : Full.Value → Option (Fin 256)
  | .node (.number (.ofNat n) .U8) [] => octet n
  | _ => none

private def localBytes (f : Schema.Func) (s : Full.Store) (j : Nat) : Option Host.Bytes := do
  let d ← f.locals[j]?
  let x ← s.locals[j]?
  guard (d.ghost = false ∧ x.kind = .array)
  let bs ← x.children.mapM byteValue
  guard (bs.length < 2^64 ∧
    (d.ty = .Slice (.Int .U8) ∨ d.ty = .Array (.Int .U8) bs.length))
  return bs

private def integer : Full.Value → Option (Schema.IntTy × Int)
  | .node (.number z t) [] => do
    guard (Data.inRange t z)
    return (t,z)
  | _ => none

private def localInt (f : Schema.Func) (s : Full.Store) (i : Nat) : Option (Schema.IntTy × Int) := do
  let d ← f.locals[i]?
  let x ← s.locals[i]?
  let (t,z) ← integer x
  guard (d.ghost = false ∧ d.ty = .Int t)
  return (t,z)

private def index (f : Schema.Func) (s : Full.Store) (i : Nat) : Option Nat := do
  let (t,z) ← localInt f s i
  guard (t = .Usize)
  return z.toNat

private def checkedRange (checks : List Full.Ticket) (j lo hi width a b : Nat) : Prop :=
  Data.Ticket.mk j [] lo width a ∈ checks ∧ Data.Ticket.mk j [] hi width b ∈ checks ∧
  a ≤ b ∧ b ≤ width

private instance (checks : List Full.Ticket) (j lo hi width a b : Nat) :
    Decidable (checkedRange checks j lo hi width a b) := by unfold checkedRange; infer_instance

private def part (f : Schema.Func) (s : Full.Store) (j : Nat) (bs : Host.Bytes) : List Schema.Proj → Option Host.Bytes
  | [] => some bs
  | [.Range lo hi] => do
    let a ← index f s lo
    let b ← index f s hi
    guard (checkedRange s.tickets j lo hi bs.length a b)
    return (bs.take b).drop a
  | _ => none

private def scalar (f : Schema.Func) (s : Full.Store) : Schema.Operand → Option (Schema.IntTy × Int)
  | .Copy i => localInt f s i
  | .Const (.Int text t) => do
    let z ← text.toInt?
    guard (text = toString z ∧ Data.inRange t z = true)
    return (t,z)
  | _ => none

def readArg (p : Schema.Program) (f : Schema.Func) (s : Full.Store) : Schema.Arg → Option Actual
  | .Value o => do
    let (t,z) ← scalar f s o
    return .scalar t z
  | .Shared q => do
    let bs ← localBytes f s q.localId
    return .shared (← part f s q.localId bs q.proj)
  | .Mut q => do
    guard (q.proj = [])
    return .buffer q.localId (← localBytes f s q.localId)
  | .Const i => do
    let xs ← Constant.bytes p i
    return .shared (← xs.mapM octet)
  | .Scratch _ => none

variable {p : Schema.Program} {f : Schema.Func} {s : Full.Store} {arg : Schema.Arg}
variable {i j : Nat} {t : Schema.IntTy} {z : Int} {bs : Host.Bytes}

private theorem guarded {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Option Unit) = some u ↔ p := by
  cases u
  by_cases h : p <;> simp [h,guard]

private theorem octetEq {n : Nat} {x : Fin 256} (ok : octet n = some x) : n = x.val := by
  unfold octet at ok
  split at ok
  · cases ok; rfl
  · contradiction

private theorem byteEq {v : Full.Value} {x : Fin 256} (ok : byteValue v = some x) :
    v = number x.val .U8 := by
  unfold byteValue at ok
  split at ok
  · rw [octetEq ok]; rfl
  · contradiction

private theorem unpackEq {α : Type} {get : α → Option (Fin 256)} {put : Fin 256 → α}
    (round : ∀ {v x}, get v = some x → v = put x) {vs : List α}
    (ok : vs.mapM get = some bs) : vs = bs.map put := by
  induction vs generalizing bs with
  | nil => simp [List.mapM_nil] at ok; subst bs; rfl
  | cons v vs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨x,one,xs,rest,rfl⟩ := ok
    rw [round one,ih rest]; rfl

/-- The whole slot is an executable byte array or slice. For an array,
    its extent must be the one declared in Core. -/
def ByteLocal (f : Schema.Func) (s : Full.Store) (j : Nat) (bs : Host.Bytes) : Prop :=
  s.locals[j]? = some (encode bs) ∧ bs.length < 2^64 ∧
  ∃ d, f.locals[j]? = some d ∧ d.ghost = false ∧
    (d.ty = .Slice (.Int .U8) ∨ d.ty = .Array (.Int .U8) bs.length)

private theorem bytesOk (ok : localBytes f s j = some bs) : ByteLocal f s j bs := by
  simp only [localBytes,Option.bind_eq_bind,Option.bind_eq_some_iff,
    guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨d,decl,⟨k,vs⟩,here,_,⟨gh,hk⟩,_,got,_,⟨len,ty⟩,rfl⟩ := ok
  simp only [Full.Value.kind,Full.Value.children] at hk got
  subst k
  rw [unpackEq (put := fun b => number b.val .U8) byteEq got] at here
  exact ⟨here,len,d,decl,gh,ty⟩

private theorem encoded (xs : Host.Bytes) :
    (xs.map (fun x => number x.val .U8)).mapM byteValue = some xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have one : byteValue (number b.val .U8) = some b := by
      change octet b.val = some b
      simp [octet,b.isLt]
    rw [List.map_cons,List.mapM_cons,one,ih]; rfl

theorem readWhole (local' : ByteLocal f s j bs) (p : Schema.Program) :
    readArg p f s (.Mut ⟨j,[]⟩) = some (.buffer j bs) := by
  obtain ⟨here,len,d,decl,gh,ty⟩ := local'
  have ok : localBytes f s j = some bs := by
    simp only [localBytes,decl,here,Option.bind_eq_bind,Option.bind_some,
      encode,Full.Value.kind,Full.Value.children,encoded]
    simp [guard,gh,len,ty]
  simp [readArg,ok,guard]

theorem readBufferLocal (ok : readArg p f s arg = some (.buffer j bs)) :
    arg = .Mut ⟨j,[]⟩ ∧ ByteLocal f s j bs := by
  cases arg <;> simp only [readArg,Option.bind_eq_bind,Option.bind_eq_some_iff,
    guarded,Prod.exists,Option.pure_def,Option.some.injEq,reduceCtorEq] at ok
  all_goals try solve | simp at ok
  case Mut q =>
    obtain ⟨_,empty,_,got,eq⟩ := ok
    cases eq
    exact ⟨by rw [← empty],bytesOk got⟩

theorem readBuffer (ok : readArg p f s arg = some (.buffer j bs)) :
    arg = .Mut ⟨j,[]⟩ ∧ s.locals[j]? = some (encode bs) :=
  ⟨(readBufferLocal ok).1,(readBufferLocal ok).2.1⟩

def IntegerLocal (f : Schema.Func) (s : Full.Store) (i : Nat) (t : Schema.IntTy) (z : Int) : Prop :=
  s.locals[i]? = some (number z t) ∧ Data.inRange t z = true ∧
  ∃ d, f.locals[i]? = some d ∧ d.ghost = false ∧ d.ty = .Int t

private theorem integerOk {x : Full.Value} (ok : integer x = some (t,z)) :
    x = number z t ∧ Data.inRange t z = true := by
  unfold integer at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,ty,eq⟩ := ok
    cases eq
    exact ⟨rfl,ty⟩
  · contradiction

private theorem localIntOk (ok : localInt f s i = some (t,z)) : IntegerLocal f s i t z := by
  simp only [localInt,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨d,decl,x,here,_,_,got,_,⟨gh,ty⟩,eq⟩ := ok
  cases eq
  obtain ⟨rfl,good⟩ := integerOk got
  exact ⟨here,good,d,decl,gh,ty⟩

private theorem scalarOk {o : Schema.Operand} (ok : scalar f s o = some (t,z)) :
    Data.inRange t z = true ∧ Full.readOperand s o = some (number z t,s) ∧
    (o = .Const (.Int (toString z) t) ∨ ∃ k, o = .Copy k ∧ IntegerLocal f s k t z) := by
  unfold scalar at ok
  split at ok
  · have inSlot := localIntOk ok
    refine ⟨inSlot.2.1,?_,.inr ⟨_,rfl,inSlot⟩⟩
    simp [Full.readOperand,Full.load,locate,inSlot.1,resolve,Full.get,number,
      Full.Value.live,Full.Value.every,filled,Full.Value.owners,Full.Kind.owns,guard]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,parsed,_,⟨text,fits⟩,eq⟩ := ok
    cases eq
    refine ⟨fits,?_,.inl (by rw [text])⟩
    simp [Full.readOperand,Full.constant,parsed,fits,guard]
  · contradiction

/-- A scalar is the ordinary executable operand with no store update. Its
    machine bounds hold whether it came from a copy or a canonical literal. -/
theorem readScalar (ok : readArg p f s arg = some (.scalar t z)) :
    Data.inRange t z = true ∧ ∃ o, arg = .Value o ∧
    Full.readOperand s o = some (number z t,s) ∧
    (o = .Const (.Int (toString z) t) ∨ ∃ k, o = .Copy k ∧ IntegerLocal f s k t z) := by
  cases arg <;> simp only [readArg,Option.bind_eq_bind,Option.bind_eq_some_iff,
    guarded,Prod.exists,Option.pure_def,Option.some.injEq,reduceCtorEq] at ok
  all_goals try solve | simp at ok
  case Value o =>
    obtain ⟨_,_,got,eq⟩ := ok
    cases eq
    have facts := scalarOk got
    exact ⟨facts.1,o,rfl,facts.2⟩

private theorem indexOk {a : Nat} (ok : index f s i = some a) :
    IntegerLocal f s i .Usize a ∧ s.nat i = some a := by
  simp only [index,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,z,got,_,rfl,rfl⟩ := ok
  have good := localIntOk got
  have nonneg : 0 ≤ z := by
    have bounds := good.2.1
    simp [Data.inRange,Data.bits,Data.signed] at bounds
    exact bounds.1
  rw [Int.toNat_of_nonneg nonneg]
  exact ⟨good,by simp [Full.Store.nat,good.1,number,guard,nonneg]⟩

private theorem live (xs : Host.Bytes) : (encode xs).live = true := by
  simp [encode,Full.Value.live,Full.Value.every,number,filled]

private theorem wholeView (here : s.locals[j]? = some (encode bs)) :
    Full.view s ⟨j,[]⟩ true = some (encode bs) := by
  have row : rowAt s ⟨j,[]⟩ =
      some ⟨encode bs,[],.array,(encode bs).children,0,(encode bs).children.length⟩ := by
    simp [rowAt,cut,locate,here,resolve,Full.get,encode,Full.Value.kind,Full.Kind.row,guard]
  have same : (Row.mk (encode bs) [] .array (encode bs).children 0 (encode bs).children.length).value =
      encode bs := by rw [Row.value,List.take_length,List.drop_zero]; rfl
  simp [Full.view,partly,row,same,live,guard]

private theorem rangeView {lo hi a b : Nat} (here : s.locals[j]? = some (encode bs))
    (low : s.nat lo = some a) (high : s.nat hi = some b)
    (valid : checkedRange s.tickets j lo hi bs.length a b) :
    Full.view s ⟨j,[.Range lo hi]⟩ true = some (encode ((bs.take b).drop a)) := by
  have row : rowAt s ⟨j,[.Range lo hi]⟩ =
      some ⟨encode bs,[],.array,(encode bs).children,a,b⟩ := by
    obtain ⟨left,right,ordered,bounded⟩ := valid
    simp [rowAt,cut,locate,here,resolve,Full.get,encode,Full.Value.kind,Full.Value.children,
      Full.Kind.row,guard,low,high,left,right,ordered,bounded]
  have same : (Row.mk (encode bs) [] .array (encode bs).children a b).value =
      encode ((bs.take b).drop a) := by
    simp only [Row.value,encode,Full.Value.children,List.map_drop,List.map_take]
  simp [Full.view,partly,row,same,live,guard]

/-- Exact provenance of the bytes exposed by a shared place. The ticket
    width is the live length of the underlying array or slice. -/
def RangeSource (f : Schema.Func) (s : Full.Store) (q : Schema.Place) (bs : Host.Bytes) : Prop :=
  (q.proj = [] ∧ ByteLocal f s q.localId bs) ∨
  ∃ (lo hi a b : Nat) (xs : Host.Bytes), q.proj = [.Range lo hi] ∧ ByteLocal f s q.localId xs ∧
    IntegerLocal f s lo .Usize a ∧ IntegerLocal f s hi .Usize b ∧
    Data.Ticket.mk q.localId [] lo xs.length a ∈ s.tickets ∧
    Data.Ticket.mk q.localId [] hi xs.length b ∈ s.tickets ∧
    a ≤ b ∧ b ≤ xs.length ∧ bs = (xs.take b).drop a ∧ bs.length = b-a

private theorem partOk {q : Schema.Place} {xs : Host.Bytes} (source : ByteLocal f s q.localId xs)
    (ok : part f s q.localId xs q.proj = some bs) :
    Full.view s q true = some (encode bs) ∧ RangeSource f s q bs := by
  obtain ⟨j,projs⟩ := q
  change ByteLocal f s j xs at source
  change part f s j xs projs = some bs at ok
  unfold part at ok
  split at ok
  · cases ok
    exact ⟨wholeView source.1,.inl ⟨rfl,source⟩⟩
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨a,low,b,high,_,valid,rfl⟩ := ok
    obtain ⟨left,lo⟩ := indexOk low
    obtain ⟨right,hi⟩ := indexOk high
    refine ⟨rangeView source.1 lo hi valid,.inr ?_⟩
    obtain ⟨first,last,ordered,bounded⟩ := valid
    exact ⟨_,_,a,b,xs,rfl,source,left,right,first,last,ordered,bounded,rfl,by
      rw [List.length_drop,List.length_take_of_le bounded]⟩
  · contradiction

/-- Each shared input agrees with the value seen through Full.view, or
    with exactly the bytes decoded at the named constant table index. -/
theorem readShared (ok : readArg p f s arg = some (.shared bs)) :
    (∃ q, arg = .Shared q ∧ Full.view s q true = some (encode bs) ∧ RangeSource f s q bs) ∨
    (∃ k, arg = .Const k ∧ Constant.bytes p k = some (bs.map Fin.val)) := by
  cases arg <;> simp only [readArg,Option.bind_eq_bind,Option.bind_eq_some_iff,
    guarded,Prod.exists,Option.pure_def,Option.some.injEq,reduceCtorEq] at ok
  all_goals try solve | simp at ok
  case Shared q =>
    obtain ⟨_,source,_,got,eq⟩ := ok
    cases eq
    exact .inl ⟨q,rfl,partOk (bytesOk source) got⟩
  case Const k =>
    obtain ⟨_,src,_,got,eq⟩ := ok
    cases eq
    rw [unpackEq (put := Fin.val) octetEq got] at src
    exact .inr ⟨k,rfl,src⟩

/-- Reading depends only on the source local, any range endpoints, and the
    recorded checks. Retired storage and other slots can differ. -/
theorem readArgCongr {out : Full.Store} (checks : out.tickets = s.tickets)
    (copied : ∀ i, arg = .Value (.Copy i) → out.locals[i]? = s.locals[i]?)
    (root : ∀ q, arg = .Shared q ∨ arg = .Mut q → out.locals[q.localId]? = s.locals[q.localId]?)
    (ends : ∀ j a b, arg = .Shared ⟨j,[.Range a b]⟩ →
      out.locals[a]? = s.locals[a]? ∧ out.locals[b]? = s.locals[b]?) :
    readArg p f out arg = readArg p f s arg := by
  have bytesEq (q : Schema.Place) (h : arg = .Shared q ∨ arg = .Mut q) :
      localBytes f out q.localId = localBytes f s q.localId := by
    unfold localBytes
    rw [root q h]
  cases arg with
  | Scratch | Const => rfl
  | Mut q => simp only [readArg,bytesEq q (.inr rfl)]
  | Value o =>
    cases o with
    | Copy i => simp only [readArg,scalar,localInt,copied i rfl]
    | Const c => cases c <;> rfl
    | Move => rfl
  | Shared q =>
    obtain ⟨j,proj⟩ := q
    have same (xs : Host.Bytes) : part f out j xs proj = part f s j xs proj := by
      unfold part
      split
      · rfl
      · rename_i a b
        obtain ⟨left,right⟩ := ends j a b rfl
        simp only [index,localInt,left,right,checks]
      · rfl
    simp only [readArg,bytesEq _ (.inl rfl),same]

#print axioms readArgCongr
#print axioms readWhole
#print axioms readBufferLocal
#print axioms readBuffer
#print axioms readScalar
#print axioms readShared
end Makoto.S1.HostLive
