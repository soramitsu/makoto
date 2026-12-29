import DataCallStoreFacts
import DataCallGenericSlice

/-! The same two symbolic bounds apply to any byte slice and either
    order of the two indices. The bindings, including the contents of
    the slice, come from the caller's own store at the call. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open Generic.Published
open Exchange (wordTy byte)
namespace Slice

def bound (i : Nat) : Term :=
  .bin .lt (.var (.free i wordTy)) (.len (.var (.free 0 (.Slice byte))))
def bounds : List Term := [bound 1,bound 2]
def call : Site :=
  { caller := 1, site := 0, target := 0, args := args,
    sym := symbols p Generic.Published.entry bounds, rows := [],
    vector := vector Generic.Published.entry, required := bounds }

variable [Meaning] {xs : List UInt8} {i j : Nat} {b : Budget}
  {z : Config Window} {s : State}

theorem checked : Checked call p := by
  constructor
  · refine ⟨⟨Generic.Published.entry,rfl,rfl,fun _ _ _ _ mem => nomatch mem⟩,
      Generic.Published.entry,builtin,rfl,rfl,?_⟩
    intro op tag _
    change some HeapOp.SliceSwap = some op at tag
    cases tag
    exact ⟨⟨_,_,_,record,rfl,rfl⟩,rfl,fun r mem _ _ facts => facts r mem⟩
  · intro f fn
    cases fn
    exact ⟨rfl,rfl⟩

theorem holds :
    (∀ h ∈ bounds, h.holds p (valuation Generic.Published.entry (input xs i j) args)) ↔
      i < xs.length ∧ j < xs.length := by
  rw [bounds,List.forall_mem_cons,List.forall_mem_singleton]
  change ((i : Int) < ((xs.map Generic.octet).map (read byte)).length ∧
    (j : Int) < ((xs.map Generic.octet).map (read byte)).length) ↔ _
  simp

theorem reachedFacts (ok : Safe xs i j) (pc : At xs i j b z s) :
    Facts [call] p z s := by
  intro w k x next dst' target actual ghosts f g top found kind fn _ _
  cases pc <;> cases top <;> cases found <;> cases kind
  cases fn
  exact ⟨call,by simp,rfl,rfl,rfl,rfl,holds.mpr ⟨ok.left,ok.right⟩⟩

omit [Meaning] in
theorem reached {n : Nat} {c : Config Window} {t : State} (pc : At xs i j b c t)
    (ran : Live machine engine p Generic.Published.entry b n c t z s) :
    At xs i j b z s := by
  induction ran with
  | here => exact pc
  | more go _ ih => exact ih (Generic.Published.preserve pc go)

omit [Meaning] in
theorem certified (ok : Safe xs i j) (b : Budget) (fuel : Nat) :
    (∀ q, Represents wire q ↔ q = p) ∧
    ((∃ out, entryAt 256 wire 1 (Generic.values xs i j) b fuel = .success out ∧
      Ensures p 1 (Generic.values xs i j) b fuel out ∧
      Lengths p Generic.Published.entry (Generic.values xs i j) out) ∨
    ∃ why k ticks, entryAt 256 wire 1 (Generic.values xs i j) b fuel = .rejected why k ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine StoreView.fromBytes (sites := [call]) (code := body) decoded accepted rfl rfl
    (admissible ok) ?_ ?_
  · intro u mem
    cases List.mem_singleton.mp mem
    exact checked
  intro start m begins k z t ran
  have pc := begins.2.2.1
  have first := begins.2.2.2.2
  have init : beginAt machine p 1 = some (cfg 0) := rfl
  rw [init] at pc
  rw [Generic.Published.prepared ok] at first
  cases pc
  cases first
  exact reachedFacts ok (reached .begin ran)

#print axioms checked
#print axioms holds
#print axioms reachedFacts
#print axioms certified
end Slice
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
