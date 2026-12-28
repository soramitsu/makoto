import GateLive
import DataCallRun

/-! Local operations used by the released gate::main::draw body. Bounds
    records are real Store tickets. A later check replaces the old ticket. -/
namespace Makoto.S1.GateRaw
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {f : Schema.Func} {s : Store} {i j : Nat} {v : Raw.Full.Value}
  {x : Int} {b : Bool} {ty : Schema.IntTy}

@[simp] theorem numberLive (x : Int) (ty : Schema.IntTy) : (number x ty).live = true := by
  simp [number,Raw.Full.Value.live,Raw.Full.Value.every,filled]

@[simp] theorem numberFree (x : Int) (ty : Schema.IntTy) : (number x ty).owners = [] := by
  simp [number,Raw.Full.Value.owners,Kind.owns]

@[simp] theorem bitLive (b : Bool) : (bit b).live = true := by
  simp [bit,Raw.Full.Value.live,Raw.Full.Value.every,filled]

@[simp] theorem bitFree (b : Bool) : (bit b).owners = [] := by
  simp [bit,Raw.Full.Value.owners,Kind.owns]

structure Good (s : Store) : Prop where
  len : s.locals.length = 10
  free : ∀ (i : Nat) (v : Raw.Full.Value), s.locals[i]? = some v → v.owners = []
  clean : clear s 1 (some 0) = true
  retired : s.retired = []

def put (s : Store) (i : Nat) (v : Raw.Full.Value) : Store :=
  {s with locals := s.locals.set i v, tickets := s.tickets.filter (·.dst != i)}

theorem putEq (h : Good s) (lt : i < 10) (v : Raw.Full.Value) :
    (put s i v).locals[i]? = some v := by
  simp [put,h.len,lt]

theorem putNe (ne : i ≠ j) : (put s i v).locals[j]? = s.locals[j]? := by
  simp [put,ne]

theorem Good.putAt (h : Good s) (i : Nat) (free : v.owners = []) : Good (put s i v) := by
  refine ⟨by simp [put,h.len],?_,?_,h.retired⟩
  · intro k w here
    by_cases eq : i = k
    · subst k
      simp [put,List.getElem?_set] at here
      exact here.2 ▸ free
    · exact h.free k w ((putNe eq).symm.trans here)
  · exact List.all_eq_true.mpr fun t mem =>
      List.all_eq_true.mp h.clean t (List.mem_filter.mp mem).1

theorem setOk (h : Good s) (lt : i < 10) (live : v.live = true) :
    Raw.Full.assign s ⟨i,[]⟩ v = some (put s i v) := by
  have inside : i < s.locals.length := h.len ▸ lt
  have old := h.free i s.locals[i] (List.getElem?_eq_getElem inside)
  simp [Raw.Full.assign,locate,resolve,Raw.Full.get,Raw.Full.patch,live,old,
    Store.replace,put,guard,inside]

theorem copy (here : s.locals[i]? = some v) (live : v.live = true) (free : v.owners = []) :
    readOperand s (.Copy i) = some (v,s) := by
  simp [readOperand,load,locate,here,resolve,Raw.Full.get,live,free,guard]

theorem execLet {rv : Schema.Rvalue} (f : Schema.Func) (h : Good s) (lt : i < 10)
    (value : compute s rv = .ok (v,s)) (live : v.live = true) :
    Raw.Full.perform f s (.Let i rv) = .ok {data := put s i v} := by
  rw [Raw.Full.perform,value]
  change (do return {data := ← must (Raw.Full.assign s ⟨i,[]⟩ v)} : X Change) = _
  rw [setOk h lt live]
  rfl

theorem copyLet (f : Schema.Func) (h : Good s) (lt : i < 10)
    (here : s.locals[j]? = some v) (live : v.live = true) :
    Raw.Full.perform f s (.Let i (.Use (.Copy j))) = .ok {data := put s i v} := by
  refine execLet f h lt ?_ live
  rw [compute,copy here live (h.free j v here)]
  rfl

theorem compareStatus (s : Store) (here : s.locals[2]? = some (number x .I64)) :
    compute s (.Binary .Eq (.Copy 2) (.Const (.Int "0" .I64))) = .ok (bit (x == 0),s) := by
  have eq : Raw.Full.binary .Eq (number x .I64) (number 0 .I64) = .ok (bit (x == 0)) := by
    rw [Bool.eq_iff_iff.mpr (show (x == 0) = true ↔ decide (x = 0) = true by simp)]
    by_cases hx : x = 0 <;>
      simp [Raw.Full.binary,require,number,Raw.Full.Value.kind,kin,Raw.Full.Value.owners,Kind.owns,
        same,sameAll,hx] <;> rfl
  rw [compute,copy here (by simp) (by simp)]
  have z : readOperand s (.Const (.Int "0" .I64)) = some (number 0 .I64,s) := by cbv
  simp only [must,bind,Except.bind,z,eq]
  rfl

theorem compareByte (s : Store) (here : s.locals[0]? = some (number x .U8)) :
    compute s (.Binary .Ne (.Copy 0) (.Const (.Int "0" .U8))) = .ok (bit (x != 0),s) := by
  rw [Bool.eq_iff_iff.mpr (show (x != 0) = true ↔ decide (x ≠ 0) = true by simp)]
  have eq : Raw.Full.binary .Ne (number x .U8) (number 0 .U8) = .ok (bit (decide (x ≠ 0))) := by
    by_cases hx : x = 0 <;>
      simp [Raw.Full.binary,require,number,Raw.Full.Value.kind,kin,Raw.Full.Value.owners,Kind.owns,
        same,sameAll,hx] <;> rfl
  rw [compute,copy here (by simp) (by simp)]
  have z : readOperand s (.Const (.Int "0" .U8)) = some (number 0 .U8,s) := by cbv
  simp only [must,bind,Except.bind,z,eq]
  rfl

def mark (s : Store) (i : Nat) : Store :=
  let u := put s i (number 0 .Usize)
  {u with tickets := ⟨0,[],i,1,0⟩ :: u.tickets}

theorem Good.markAt (h : Good s) (far : 2 ≤ i) : Good (mark s i) := by
  have done := h.putAt i (numberFree 0 .Usize)
  refine ⟨done.len,done.free,?_,done.retired⟩
  change (i != 1 && some i != some 0 && clear (put s i (number 0 .Usize)) 1 (some 0)) = true
  simp [done.clean,show i ≠ 1 by omega,show i ≠ 0 by omega]

abbrev array (x : Int) := Raw.Full.Value.node .array [number x .U8]

theorem bounds (h : Good s) (lt : i < 10) (valid : Raw.Full.checked f i = true)
    (here : s.locals[0]? = some (array x)) :
    Raw.Full.perform f s (.BoundsCheck i (.Const (.Int "0" .Usize)) ⟨0,[]⟩) =
      .ok {data := mark s i} := by
  have row : rowAt s ⟨0,[]⟩ = some ⟨array x,[],.array,[number x .U8],0,1⟩ := by
    simp [rowAt,Raw.Full.cut,locate,here,resolve,Raw.Full.get,array,Raw.Full.Value.kind,Kind.row,
      Raw.Full.Value.children,guard]
  rw [Raw.Full.perform,valid]
  have z : readOperand s (.Const (.Int "0" .Usize)) = some (Raw.Full.Value.node (.number 0 .Usize) [],s) := by cbv
  have n : decide ((0 : Int) ≤ 0 ∧ (0 : Int) < ↑((1 : Nat)-0)) = true := by decide
  simp only [z,row,require,must,bind,Except.bind,ite_true,n,setOk h lt (numberLive 0 .Usize)]
  rfl

theorem indexed (h : Good s) (lt : i < 10) (far : 2 ≤ i) (here : s.locals[0]? = some (array x)) :
    compute (mark s i) (.Load ⟨0,[.Index i]⟩) = .ok (number x .U8,mark s i) := by
  have base : (mark s i).locals[0]? = some (array x) := (putNe (by omega : i ≠ 0)).trans here
  have idx : (mark s i).nat i = some 0 := by
    have ix : (mark s i).locals[i]? = some (number 0 .Usize) := putEq h lt _
    simp [Store.nat,ix,number,guard]
  have ticket : Raw.Data.Ticket.mk 0 [] i 1 0 ∈ (mark s i).tickets := List.mem_cons_self
  have loaded : load (mark s i) ⟨0,[.Index i]⟩ = some (number x .U8) := by
    simp [load,locate,base,resolve,array,Raw.Full.get,Kind.row,idx,ticket,guard]
  rw [compute,loaded]
  change (do require (number x .U8).owners.isEmpty; return (number x .U8,mark s i) : X _) = _
  rw [numberFree]
  rfl

end Makoto.S1.GateRaw
