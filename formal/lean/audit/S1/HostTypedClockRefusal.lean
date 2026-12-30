import HostTypedClockAccept

/-! Identify a concrete incompatible wake. A bad clock order or a
    negative monotonic-clock result is never a reason for refusal.
    Only the agreement of a sleep with the singleton scheduler matters. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {m : Machine.Memory obs} {d : Machine.Change obs} {q : Raw.Config C}
    {r : Reading}

variable {codes : Codes Raw.Full.Value} {t : Meter} {xs : List Reading}

def Conflict (codes : Codes Raw.Full.Value) (t : Meter)
    (rel : Bool) (d : Nat) (z : Int) : Prop :=
  number z .I64 ≠ codes.ok ∨
    (t.now < wakeAt t.now rel d ∧ wakeAt t.now rel d = never)

def Incompatible (codes : Codes Raw.Full.Value) (t : Meter) (xs : List Reading) : Prop :=
  ∃ before rel d z after u, xs = before ++ .sleep rel d z :: after ∧
    forecast codes t before = some u ∧ Conflict codes u rel d z

theorem refused {rel : Bool} {d : Nat} {z : Int} :
    (Reading.sleep rel d z).accept codes t.now = false ↔ Conflict codes t rel d z := by
  by_cases same : number z .I64 = codes.ok <;> simp [Reading.accept,Conflict,same]

theorem append (codes : Codes Raw.Full.Value) (t : Meter) (xs ys : List Reading) :
    forecast codes t (xs ++ ys) = (forecast codes t xs).bind (fun u => forecast codes u ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons r xs ih =>
    simp only [List.cons_append,forecast]
    split
    · exact ih _
    · rfl

theorem refusalIff : forecast codes t xs = none ↔ Incompatible codes t xs := by
  constructor
  · induction xs generalizing t with
    | nil => intro bad; contradiction
    | cons r xs ih =>
      intro bad
      rw [forecast] at bad
      cases good : r.accept codes t.now with
      | true =>
        rw [if_pos good] at bad
        obtain ⟨before,rel,d,z,after,u,rfl,seen,no⟩ := ih bad
        exact ⟨r::before,rel,d,z,after,u,rfl,by rw [forecast,if_pos good]; exact seen,no⟩
      | false =>
        cases r with
        | other | steady => contradiction
        | sleep rel d z => exact ⟨[],rel,d,z,xs,t,rfl,rfl,refused.mp good⟩
  · rintro ⟨before,rel,d,z,after,u,rfl,seen,no⟩
    rw [append,seen,Option.bind_some,forecast,refused.mpr no]
    rfl

theorem noSleep (quiet : ∀ rel d z, Reading.sleep rel d z ∉ xs) :
    ∃ u, forecast codes t xs = some u := by
  cases result : forecast codes t xs with
  | some u => exact ⟨u,rfl⟩
  | none =>
    obtain ⟨before,rel,d,z,after,_,rfl,_⟩ := refusalIff.mp result
    exact False.elim (quiet rel d z (by simp))

#print axioms refusalIff
#print axioms noSleep
end Makoto.S1.Cooperative.Network.Typed.Clock
