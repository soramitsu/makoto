/-!
The provider presents certificate and negotiation facts after a successful
TLS call. Only that transition can create an active stream. The validity
of those facts and the behavior of the network remain external.
-/
namespace Windows.Tls

inductive Role where
  | unauthenticated | verified | client | server
  deriving DecidableEq

structure Facts where
  clientAuth : Bool
  peer : Bool
  valid : Bool
  offered : Bool
  selected : Bool
  matched : Bool
  deriving DecidableEq

def admit (role : Role) (f : Facts) : Bool :=
  let authenticated := f.peer && f.valid
  let negotiated := f.offered && f.selected && f.matched
  match role with
  | .unauthenticated => f.peer && negotiated
  | .verified | .client => authenticated && (!f.selected || negotiated)
  | .server => (!f.clientAuth || authenticated) &&
      (negotiated || (!f.offered && !f.selected))

inductive Reply where
  | wait (ready : Bool)
  | error
  | finished (facts : Facts)
  deriving DecidableEq

inductive Status where
  | pending | closed | active
  deriving DecidableEq

/-- Each wait stands for a WANT_READ or WANT_WRITE and the resulting
    scheduler decision. A timeout or cancellation yields false. -/
def run (role : Role) : List Reply → Status
  | [] => .pending
  | .wait true :: rest => run role rest
  | .finished f :: _ => if admit role f then .active else .closed
  | _ => .closed

theorem active_iff (role : Role) (history : List Reply) :
    run role history = .active ↔
      ∃ (n : Nat) (f : Facts) (rest : List Reply),
        history = List.replicate n (.wait true) ++ .finished f :: rest ∧ admit role f = true := by
  constructor
  · induction history with
    | nil => simp [run]
    | cons r rest ih =>
      cases r with
      | error => simp [run]
      | wait ready =>
        cases ready with
        | false => simp [run]
        | true =>
          intro h
          obtain ⟨n, f, tail, eq, ok⟩ := ih h
          exact ⟨n + 1, f, tail, by simp [List.replicate_succ, eq], ok⟩
      | finished f =>
        intro h
        exact ⟨0, f, rest, rfl, by simpa [run] using h⟩
  · rintro ⟨n, f, rest, rfl, ok⟩
    induction n with
    | zero => simp [run, ok]
    | succ n ih => simpa [List.replicate_succ, run] using ih

theorem ready_prefix (role : Role) (n : Nat) (rest : List Reply) :
    run role (List.replicate n (.wait true) ++ rest) = run role rest := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, run] using ih

theorem stop_after_wait (role : Role) (n : Nat) (rest : List Reply) :
    run role (List.replicate n (.wait true) ++ .wait false :: rest) = .closed := by
  simp [ready_prefix, run]

theorem stop_after_error (role : Role) (n : Nat) (rest : List Reply) :
    run role (List.replicate n (.wait true) ++ .error :: rest) = .closed := by
  simp [ready_prefix, run]

theorem terminal (role : Role) (n : Nat) (f : Facts) (rest : List Reply) :
    run role (List.replicate n (.wait true) ++ .finished f :: rest) =
      (if admit role f then .active else .closed) := by
  rw [ready_prefix, run]

theorem require_client_certificate (f : Facts) (required : f.clientAuth = true)
    (ok : admit .server f = true) : f.peer = true ∧ f.valid = true := by
  simp [admit, required] at ok
  exact ok.1

theorem require_protocol (f : Facts) (configured : f.offered = true)
    (ok : admit .server f = true) : f.selected = true ∧ f.matched = true := by
  simp [admit, configured] at ok
  exact ok.2

end Windows.Tls
