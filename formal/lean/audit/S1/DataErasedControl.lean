import DataErasedScalar

/-! Erasure in the real one-frame interpreter. A prefix of ghost
    instructions leaves the store unchanged. Each outer instruction
    still consumes one tick, one unit of evaluator fuel, and one
    history entry. Inner proof steps consume none of those. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def atCode (c : Config Window) (w : Window) (k : Spine Window) (tick : Nat) :=
  {c with live := {c.live with stack := .block w::k,waited := false},ticks := tick}

def prior (s : Store) (out : Outcome Window Store Value Fault) :
    Nat → Outcome Window Store Value Fault
  | 0 => out
  | n+1 => (prior s out n).before {data := s}

def ghost (stmt : Stmt) : Bool :=
  match stmt.kind with | .Ghost _ => true | _ => false

variable {p : Program} {f : Func} {s : Store} {b : Budget} {c : Config Window}
    {w : Window} {k : Spine Window} {tick fuel : Nat} {proofs code : Block}

theorem skip (pos : machine.rest w = proofs ++ code) (only : proofs.all ghost = true)
    (shape : typed p f s = true) (time : tick + proofs.length ≤ b.steps) :
    ∃ v, machine.rest v = code ∧
      drive machine Full.engine p f b (fuel + proofs.length) (atCode c w k tick) s =
        prior s (drive machine Full.engine p f b fuel (atCode c v k (tick+proofs.length)) s)
          proofs.length := by
  induction proofs generalizing w tick with
  | nil => exact ⟨w,pos,rfl⟩
  | cons stmt rest ih =>
    simp only [List.cons_append] at pos
    simp only [List.all_cons,Bool.and_eq_true] at only
    have current := machine.current w
    rw [pos] at current
    obtain ⟨⟨step₀,y⟩,found,eq⟩ := Option.map_eq_some_iff.mp current
    have after : machine.rest y = rest ++ code := congrArg Prod.snd eq
    have item : step₀ = stmt := congrArg Prod.fst eq
    subst step₀
    simp only [List.length_cons] at time
    obtain ⟨v,suffix,tail⟩ := ih (tick := tick+1) after only.2 (by omega)
    refine ⟨v,suffix,?_⟩
    have now : tick < b.steps := by omega
    have room : spent machine b (atCode c w k tick) = false := by
      simp [spent,atCode,found,Nat.not_le.mpr now]
    have simple : ∃ g, stmt.kind = .Ghost g := by
      have only := only.1
      unfold ghost at only
      split at only <;> first | exact ⟨_,by assumption⟩ | contradiction
    obtain ⟨g,eq⟩ := simple
    have reply : effectAt machine Full.engine p f s (atCode c w k tick).live.stack =
        .ok {data := s} := by
      change effectAt machine Full.engine p f s (.block w::k) = _
      rw [effectAt,found]
      simp only [Full.engine,eq,Full.perform]
    have event : step machine p b {} (atCode c w k tick) =
        ⟨.next,.running,atCode c y k (tick+1)⟩ := by
      rw [Static.fetched' (k := k) rfl found now rfl]
      obtain ⟨op,site,span⟩ := stmt
      change op = _ at eq
      subst op
      rfl
    have shaped : Full.engine.shape p f s = true := shape
    rw [List.length_cons,show fuel+(rest.length+1) = (fuel+rest.length)+1 by omega,
      show tick+(rest.length+1) = tick+1+rest.length by omega,prior]
    simp only [drive,room,Bool.false_eq_true,if_false,reply,shaped,if_true,event,tail]

theorem histories (s : Store) (out : Answer Window Store Value) (n : Nat) :
    prior s (.success out) n = .success {out with
      choices := List.replicate n {} ++ out.choices,
      history := List.replicate n s ++ out.history} := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prior,ih,List.replicate_succ,List.replicate_succ];rfl

theorem refusal (s : Store) (e : Fault) (site tick n : Nat) :
    prior s (.rejected e site tick) n = .rejected e site tick := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prior,ih];rfl

#print axioms skip
#print axioms histories
#print axioms refusal
end Makoto.S1.Raw.Full.Goal.Erased
