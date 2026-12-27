import HostHeapDepthEffect
import HostHeapDepthControl

/-! Compare a compulsory return at one depth with the same obligation at
    greater depth. In the other direction the smaller stack can exhaust
    its space, and no other new rejection is permitted. -/
namespace Makoto.S1.HostReserve.VC.Depth
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {k n : Nat}
  {s : State} {c : Config Window} {b : Budget} {d : Change} {Q : Goal Window}

def respects (Q : Goal Window) :=
  ∀ k c s v, Q c (expand k s) v ↔ Q c s v

def larger (b : Budget) (k : Nat) := {b with depth := b.depth+k}

def Leads (p : Schema.Program) (f : Func) (obs : Obs) (b : Budget) (Q : Goal Window)
    (n : Nat) (c : Config Window) (s : State) (k : Nat) :=
  (generate machine p f obs b false Q n c s →
    generate machine p f obs (larger b k) false Q n c (expand k s)) ∧
  (generate machine p f obs (larger b k) true Q n c (expand k s) →
    generate machine p f obs b true Q n c s)

theorem carry (post : respects Q)
    (eq : Raw.step machine p (larger b k) d.advice c = Raw.step machine p b d.advice c)
    (next : Calls.shape p d.data.calls = true →
      (Raw.step machine p b d.advice c).status = .running → d.result = none →
      Leads p f obs b Q n (Raw.step machine p b d.advice c).state d.data k) :
    let small := fun limit => follow machine p b limit Q (generate machine p f obs b limit Q n) c (.ok d)
    let big := fun limit => follow machine p (larger b k) limit Q
      (generate machine p f obs (larger b k) limit Q n) c (.ok (expanded k d))
    (small false → big false) ∧ (big true → small true) := by
  simp only [follow,expanded]
  rw [eq]
  have shape : Calls.shape p (expand k d.data).calls = Calls.shape p d.data.calls := rfl
  have finish : ∀ v, Calls.finish p (expand k d.data).calls v = Calls.finish p d.data.calls v := fun _ => rfl
  rw [shape]
  cases st : (Raw.step machine p b d.advice c).status <;> cases val : d.result <;>
    simp only [finish,show ∀ u v, Q u (expand k d.data) v ↔ Q u d.data v from fun u v => post k u d.data v, imp_self,and_self] <;> try exact True.intro
  exact ⟨fun h => ⟨h.1,(next h.1 st val).1 h.2⟩,fun h => ⟨h.1,(next h.1 st val).2 h.2⟩⟩

theorem transfer (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (post : respects Q) (sync : Calls.Synced b c s.calls) : Leads p f obs b Q n c s k := by
  induction n generalizing c s with
  | zero => exact ⟨id,fun _ => rfl⟩
  | succ n ih =>
    unfold Leads
    simp only [generate,VC.step,Machine.VC.Depth.sameSpent (b := b) (b' := larger b k) rfl]
    cases used : spent machine b c with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,if_false]
      suffices point : ∀ (bit : Bool) (x : Machine.Choice obs),
          let small := fun limit => follow machine p b limit Q
            (generate machine p f obs b limit Q n) c (select (operation machine p f s c.live.stack) bit x)
          let big := fun limit => follow machine p (larger b k) limit Q (generate machine p f obs (larger b k) limit Q n)
            c (select (operation machine p f (expand k s) c.live.stack) bit x)
          (small false → big false) ∧ (big true → small true) from
        ⟨fun h i j => (point i j).1 (h i j),fun h i j => (point i j).2 (h i j)⟩
      intro bit x
      have agree := selectAt (p := p) (f := f) (k := k) (s := s) (stack := c.live.stack) (bit := bit) (x := x)
      rcases agree with cut | equal
      · rw [cut]
        exact ⟨fun h => False.elim (Bool.noConfusion h.2),fun _ => ⟨rfl,rfl⟩⟩
      rw [equal]
      cases hit : select (operation machine p f s c.live.stack) bit x with
      | error => exact ⟨id,id⟩
      | ok d =>
        obtain ⟨same,go⟩ := control decl hosts sync hit k
        exact carry (k := k) (obs := obs) (n := n) (f := f) (c := c) (d := d) (p := p) (b := b) post same (fun shape st v => ih (go shape st v))

end Makoto.S1.HostReserve.VC.Depth
