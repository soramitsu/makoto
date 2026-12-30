import HostHeapExportStart

/-! An entire package of option-returning functions. Each body has
    a derived output label and draw count. The caller passes only
    canonical Core, its arguments and the usual resource allowances. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
open Alias (point)

def accepts (p : Schema.Program) (a : Interface) :=
  p.specFns.isEmpty && p.lemmas.isEmpty && p.examples.isEmpty &&
  (p.fns.any fun g => g.body.isSome) &&
  p.fns.zipIdx.all fun (g,i) =>
    if g.body.isSome then (check p g a).isSome else
      decide (Calls.opOf g = some .SharedTryNew) && linkedOp p a i .SharedTryNew

def verify (bs : List UInt8) (a : Interface) : Option Schema.Program := do
  let p ← decodeAll bs
  guard (accepts p a)
  return p

def enter (p : Schema.Program) (a : Interface) (q : VC.Input) (o : Heap.Oracle) :
    Outcome Window State (Option Cell) Full.Fault :=
  if q.budget.depth = 0 then .rejected .limit 0 0 else
  match p.fns[q.fid]?,Raw.beginAt machine p q.fid with
  | some f,some c =>
    match Calls.prepare p f q.args with
    | some s => drive machine (engine a o) p f q.budget q.fuel c (initial s q.next q.fuel)
    | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

def entry (bs : List UInt8) (a : Interface) (q : VC.Input) (o : Heap.Oracle) :=
  match decodeAll bs with
  | some p => enter p a q o
  | none => .rejected .invalid 0 0

def Safe (bs : List UInt8) (p : Schema.Program) (f : Func) (a : Interface) (q : VC.Input)
    (o : Heap.Oracle) (code : Block) (u : Pending) (count : Nat) : Prop :=
  match entry bs a q o with
  | .rejected why .. => why = .limit ∧
    (q.budget.depth = 0 ∨ q.budget.steps < code.length ∨ q.fuel < code.length)
  | .success out =>
    Full.Correct machine (engine a o) p f q.budget
      (point q.fid (machine.start code) [] 0) (initial (inputs f q.args) q.next q.fuel) out ∧
    out.state.ticks = code.length ∧ out.history.length = code.length ∧
    Final p f a o q.args q.next u count out

variable {bs : List UInt8} {p : Schema.Program} {a : Interface} {f : Func}
    {q : VC.Input} {code : Block} {o : Heap.Oracle} {u : Pending} {count : Nat}

theorem sound (read : decodeAll bs = some p) (idx : p.fns[q.fid]? = some f)
    (fn : f.body = some code) (test : check p f a = some (u,count))
    (good : Static.Admissible p f q.args) (oracle : Heap.Oracle) :
    Safe bs p f a q oracle code u count := by
  obtain ⟨h,_,body,scanOk⟩ := checked test
  cases Option.some.inj (body.symm.trans fn)
  have first : beginAt machine p q.fid = some (point q.fid (machine.start code) [] 0) := by
    simp only [beginAt,idx,fn,Option.bind_eq_bind,Option.bind_some]
    rfl
  by_cases short : q.budget.depth = 0
  · simp [Safe,entry,read,enter,short]
  simp only [Safe,entry,read,enter,short,if_false,idx,first,prepared h good]
  have result := execute (o := oracle) (tick := 0) (fid := q.fid) h good
    (ready h good q.next q.fuel) (machine.init code) scanOk q.budget q.fuel
    (by simp [initial,BoxOracle.initial])
  cases ran : drive machine (engine a oracle) p f q.budget q.fuel
      (point q.fid (machine.start code) [] 0) (initial (inputs f q.args) q.next q.fuel) with
  | rejected why site tick =>
    rw [ran] at result
    exact ⟨result.1,.inr (by simpa only [point,Nat.zero_add] using result.2)⟩
  | success out =>
    rw [ran] at result
    exact ⟨result.1,by simpa only [point,Nat.zero_add] using result.2⟩

theorem fromBytes (ok : verify bs a = some p) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∀ i g body, p.fns[i]? = some g → g.body = some body →
      ∃ label n, check p g a = some (label,n) ∧
        ∀ request : VC.Input, request.fid = i → Static.Admissible p g request.args →
          ∀ oracle, Safe bs p g a request oracle body label n := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨p,read,_,pass,rfl⟩ := ok
  refine ⟨Raw.uniqueAt read,?_⟩
  intro i g body atFn actual
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 (g,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr atFn)
  simp only [actual,Option.isSome_some,if_true,Option.isSome_iff_exists,Prod.exists] at row
  obtain ⟨label,n,test⟩ := row
  exact ⟨label,n,test,fun request same good => sound read (same.symm ▸ atFn) actual test good⟩

#print axioms sound
#print axioms fromBytes
end Makoto.S1.HostReserve.Shared.Export
