import PushHeaders
import PushPayload

/-!
Walk the eight guard/store groups in instruction order. The header
memory changes after every payload store. A taken growth edge reports
the destination word and both memories there, without executing any
allocator code. An unreadable length, capacity or base fails closed.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option format.width 200

def cold (c : Nat) := if c < 7 then 97 + 3*c else 140
def increment (v : Vectors) (c : Nat) := BitVec.ofNat 64 (v c).len + 1

structure Buffers where
  head : Memory
  data : Memory

def Ready (u : Buffers) (p : Word) (v : Vectors) (b : Bases) :=
  LiveHeaders u.head p v b ∧ Mirrors u.data v b ∧ Allocated v b

def written (u : Buffers) (p : Word) (v : Vectors) (b : Bases) (r : Row) (n : Nat) : Buffers :=
  ⟨writePrefix u.head p (increment v) n,paint u.data v b r n⟩

inductive Exit where
  | done (u : Buffers)
  | grow (pc : Nat) (u : Buffers)

def walk (p : Word) (r : Row) : Nat → Nat → Buffers → Option Exit
  | 0, _, u => some (.done u)
  | fuel+1, c, u => do
    let i ← read64 u.head (offset p (24*c + 16))
    let cap ← read64 u.head (offset p (24*c))
    if i = cap then return .grow (cold c) u
    let x8 ← read64 u.head (offset p (24*c + 8))
    let data := putBytes u.data (address x8 i (wide c)) r c
    let head := write64 u.head (offset p (24*c + 16)) (i+1)
    walk p r fuel (c+1) ⟨head,data⟩

variable {u : Buffers} {v : Vectors} {b : Bases} {p : Word}

private theorem runTo (h : LiveHeaders u.head p v b) (r : Row) (stop : Nat)
    (limit : stop ≤ 8)
    (openGuards : ∀ j, j < stop → BitVec.ofNat 64 (v j).len ≠ BitVec.ofNat 64 (v j).cap)
    (full : stop < 8 → (v stop).len = (v stop).cap)
    (fuel c : Nat) (pos : c ≤ stop) (span : c + fuel = 8) :
    walk p r fuel c (written u p v b r c) =
      some (if stop = 8 then .done (written u p v b r stop)
            else .grow (cold stop) (written u p v b r stop)) := by
  induction fuel generalizing c with
  | zero =>
    have : stop = 8 := by omega
    subst stop
    have : c = 8 := by omega
    subst c
    rfl
  | succ n ih =>
    have hc : c < 8 := by omega
    obtain ⟨i,cap,base⟩ := before h (increment v) c hc
    rw [walk]
    by_cases here : c = stop
    · subst stop
      simp only [written,i,cap,Option.bind_eq_bind,Option.bind_some,full hc,
        if_true,if_neg (show c ≠ 8 by omega)]
      rfl
    · have free := openGuards c (by omega)
      simp only [written,i,cap,base,Option.bind_eq_bind,Option.bind_some,if_neg free]
      exact ih (c+1) (by omega) (by omega)

theorem complete (h : LiveHeaders u.head p v b) (a : Allocated v b)
    (ok : spare v = true) (r : Row) :
    walk p r 8 0 u = some (.done (written u p v b r 8)) :=
  runTo h r 8 (by decide) (fun c hc => (safe a ok r c hc).guard)
    (by intro hk; omega) 8 0 (by decide) rfl

/-- This is a partial update, including all preceding length stores. -/
theorem growth (h : LiveHeaders u.head p v b) (r : Row) (c : Nat) (hc : c < 8)
    (prior : ∀ j, j < c → BitVec.ofNat 64 (v j).len ≠ BitVec.ofNat 64 (v j).cap)
    (full : (v c).len = (v c).cap) :
    walk p r 8 0 u = some (.grow (cold c) (written u p v b r c)) := by
  have path := runTo h r c (by omega) prior (fun _ => full) 8 0 (by omega) rfl
  rw [if_neg (show c ≠ 8 by omega)] at path
  exact path

theorem live (h : Ready u p v b) (ok : spare v = true) (r : Row) :
    Ready (written u p v b r 8) p (append stores v r) b :=
  ⟨headers h.1 h.2.2 ok r,painted h.2.2 ok h.2.1 r,allocated h.2.2 ok r⟩

#print axioms complete
#print axioms growth
#print axioms live
end NiuePay.A64.Deferred.Capture.Projection.Pusher
