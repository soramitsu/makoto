import DataCallStoreFacts
import DataCallCapacityPath
import DataCallCapacityWire

/-! A single point for all guarded pushes. The path gives only the
    comparison and equality between the two measured temporaries and
    the dimensions of the current vector. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open Generic.Capacity
open Exchange (wordTy dst)
namespace Push

def n : Term := .var (.free 2 wordTy)
def c : Term := .var (.free 3 wordTy)
def v := StoreView.vector Generic.Capacity.entry
def branch : Term := .bin .eq (.test false (.bin .lt n c)) .yes
def facts : List Term := [branch,.bin .eq n v.size,.bin .eq c v.capacity]
def need : Term := .bin .lt v.size v.capacity
def call : Site :=
  { caller := 2, site := 4, target := 1, args := args,
    sym := symbols p Generic.Capacity.entry facts, rows := [], vector := v, required := [need] }

variable [Meaning]

theorem checked : Checked call p := by
  constructor
  · refine ⟨⟨Generic.Capacity.entry,rfl,rfl,fun _ _ _ _ mem => nomatch mem⟩,
      Generic.Capacity.entry,push,rfl,rfl,?_⟩
    intro op tag _
    change some HeapOp.VecPush = some op at tag
    cases tag
    refine ⟨⟨_,_,_,pushRecord,rfl,rfl⟩,rfl,?_⟩
    intro r mem ρ _ trueAt
    rw [show r = need from List.mem_singleton.mp mem]
    change ∀ h ∈ facts, h.holds p ρ at trueAt
    simp only [facts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Term.holdsEq] at trueAt
    have lt : (Term.bin .lt n c).holds p ρ := judgedYes.mp trueAt.1
    rw [Term.holdsLt,trueAt.2.1,trueAt.2.2.1] at lt
    exact lt
  · intro f fn
    cases fn
    exact ⟨rfl,rfl⟩

theorem path (a : Input) (yes : a.room = true) :
    ∀ h ∈ facts, h.holds p (valuation Generic.Capacity.entry a.guarded args) := by
  have lt : a.xs.length < a.cap := of_decide_eq_true yes
  have dim : dimensions a.guarded args = (a.xs.length,a.cap) := by
    simp only [args,dimensions,Generic.Capacity.vector a a.guarded rfl,Input.vector,List.length_map]
  simp only [facts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,Term.holdsEq]
  refine ⟨judgedYes.mpr ?_,?_,?_,trivial⟩
  · change (a.xs.length : Int) < a.cap
    omega
  · change Image.int a.xs.length = .int (dimensions a.guarded args).1
    rw [dim]
  · change Image.int a.cap = .int (dimensions a.guarded args).2
    rw [dim]

theorem reachedFacts (a : Input) (b : Budget) {z : Config Window} {s : State} (pc : At a b z s) :
    Facts [call] p z s := by
  intro w k x next dst' i xs ghosts f g top found kind fn target duty
  cases pc <;> cases top <;> cases found <;> cases kind <;> cases fn <;> cases target
  · rcases duty with no | ⟨op,tag,need⟩
    · exact (no rfl).elim
    · change some HeapOp.VecCapacity = some op at tag
      cases tag; contradiction
  · exact ⟨call,by simp,rfl,rfl,rfl,rfl,path a (by assumption)⟩

omit [Meaning] in
theorem certified (a : Input) (b : Budget) (fuel : Nat) :
    (∀ q, Represents wire q ↔ q = p) ∧
    ((∃ out, entryAt 256 wire 2 a.values b fuel = .success out ∧
      Ensures p 2 a.values b fuel out ∧ Lengths p Generic.Capacity.entry a.values out) ∨
    ∃ why i ticks, entryAt 256 wire 2 a.values b fuel = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine StoreView.fromBytes (sites := [call]) (code := body) decoded accepted rfl rfl a.admissible ?_ ?_
  · intro u mem
    cases List.mem_singleton.mp mem
    exact checked
  intro start m begins k z t ran
  have pc := begins.2.2.1
  have first := begins.2.2.2.2
  have init : beginAt machine p 2 = some (cfg 0) := rfl
  rw [init] at pc
  rw [a.prepared] at first
  cases pc
  cases first
  exact reachedFacts a b (Generic.Capacity.reached a b .initial ran)

#print axioms checked
#print axioms path
#print axioms reachedFacts
#print axioms certified
end Push
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
