import WindowsStdinCalls

/-! Count completed byte reads by the instructions reached, even on EOF.
    A call can observe only the next cell. Every other effect preserves
    the cursor, including heap operations and returns from nested calls. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full HostReserve.VC
open Depth (Tracks)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Agree (n : Nat) (u v : Calls.Oracle) := ∀ j, j < n → u j = v j

def drop (n : Nat) (v : Calls.Oracle) : Calls.Oracle := fun j => v (j+n)

variable {m n : Nat} {u v : Calls.Oracle}

theorem drop_zero (v : Calls.Oracle) : drop 0 v = v := rfl

theorem drop_comp (m n : Nat) (v : Calls.Oracle) : drop n (drop m v) = drop (m+n) v := by
  funext j
  simp only [drop,Nat.add_assoc,Nat.add_comm n m]

theorem Agree.mono (h : Agree n u v) (le : m ≤ n) : Agree m u v :=
  fun j lt => h j (Nat.lt_of_lt_of_le lt le)

theorem agree_drop (h : Agree (m+n) u v) : Agree n (drop m u) (drop m v) :=
  fun j lt => h (j+m) (by omega)

def charge (p : Schema.Program) : StmtKind → Nat
  | .Call dst (.Fn i) args ghosts => if Calls.readSite p dst i args ghosts then 1 else 0
  | _ => 0

def debit (p : Schema.Program) : Raw.Spine Raw.Window → Nat
  | .block w :: _ => match Raw.machine.fetch w with
    | some (stmt,_) => charge p stmt.kind
    | none => 0
  | _ => 0

variable {p : Schema.Program} {s : Calls.State} {dst : Option Nat} {i : Nat}
    {args : List Schema.Arg} {ghosts : List Schema.Spec} {f : Func}

theorem reach (same : Agree (charge p (.Call dst (.Fn i) args ghosts)) s.input v) :
    Tracks (Bounded.changed (drop (charge p (.Call dst (.Fn i) args ghosts)) v))
      (Calls.reach p s dst i args ghosts)
      (Calls.reach p (Bounded.replace v s) dst i args ghosts) := by
  unfold Calls.reach
  cases idx : p.fns[i]? with
  | none => exact .inr rfl
  | some g =>
    simp only [charge,Calls.readSite,idx,Option.any_some,must,Bind.bind,Except.bind] at same ⊢
    cases read : Calls.readTarget g dst args ghosts <;> rw [read] at same
    · simp only [Bool.false_eq_true,ite_false,drop_zero]
      cases Calls.opOf g with
      | some => exact Bounded.serve
      | none =>
        cases Calls.output g dst args ghosts with
        | none => exact Bounded.call
        | some out =>
          unfold Calls.emit
          simp only [Bounded.replace]
          split <;> exact .inr rfl
    · obtain ⟨l,rfl,_,_,heap,_⟩ := Calls.readParts read
      have first : s.input 0 = v 0 := same 0 (by decide)
      have silent : Calls.output g (some l) args ghosts = none := by simp [Calls.output]
      simp only [heap,silent,ite_true,Calls.receive,Bounded.replace,first]
      apply Tracks.bind
      intro
      exact .inr rfl

theorem perform {op : StmtKind} (same : Agree (charge p op) s.input v) :
    Tracks (Bounded.changed (drop (charge p op) v)) (Calls.perform p s op)
      (Calls.perform p (Bounded.replace v s) op) := by
  unfold Calls.perform
  apply Tracks.bind; intro
  apply Tracks.bind; intro
  split
  · exact reach same
  · rename_i arg
    cases arg with
    | none => exact Bounded.answer
    | some => apply Tracks.bind; rintro ⟨_,_⟩; exact Bounded.answer
  · apply Tracks.bind; intro
    cases op <;> try exact .inr rfl
    rename_i dst target args ghosts notCall _
    cases target
    exact False.elim (notCall _ _ _ _ rfl)

theorem effectInput {k : Raw.Spine Raw.Window} {d : Calls.Change}
    (ok : effectAt Raw.machine Calls.engine p f s k = .ok d)
    (same : Agree (debit p k) s.input v) :
    effectAt Raw.machine Calls.engine p f {s with input := v} k =
      .ok (Bounded.changed (drop (debit p k) v) d) := by
  have hit : Tracks (Bounded.changed (drop (debit p k) v))
      (effectAt Raw.machine Calls.engine p f s k)
      (effectAt Raw.machine Calls.engine p f {s with input := v} k) := by
    cases k with
    | nil => exact .inr rfl
    | cons fr rest =>
      cases fr with
      | loop l phase _ =>
        cases phase <;> first | exact .inr rfl | exact Bounded.branch
      | block x =>
        simp only [effectAt,debit] at same ⊢
        cases t : Raw.machine.fetch x <;> rw [t] at same
        · exact .inr rfl
        · exact perform same
  rw [ok] at hit
  exact hit.resolve_left (by intro h; contradiction)

#print axioms drop_zero
#print axioms drop_comp
#print axioms Agree.mono
#print axioms agree_drop
#print axioms reach
#print axioms perform
#print axioms effectInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
