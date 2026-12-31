import HostTypedLocal
import HostTypedSolo
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

/-- The payload is used only in the last answer. -/
def supply (idle value : U) : List Raw.Advice → List (Answer U)
  | [] => []
  | a::rest => encode (if rest.isEmpty then value else idle) a :: supply idle value rest

theorem supplyLength (idle value : U) (xs : List Raw.Advice) :
    (supply idle value xs).length = xs.length := by
  induction xs <;> simp_all [supply]

structure Playback (C S U : Type) where
  state : System C U
  data : S
  answers : List (Answer U)
  history : List S

/-- Compute each reply from the current typed store and run the
    scheduler before requesting another. The driver receives no
    future answers, exit value or choice of task. -/
def play [DecidableEq U] (cur : Raw.Cursor C) (eng : Raw.Full.Engine S U E)
    (p : Program) (f : Func) (b : Raw.Budget) (codes : Codes U) (idle : U) :
    Nat → System C U → S → Option (Playback C S U)
  | 0,_,_ => none
  | n+1,x,m => do
    let q ← x.stack x.pool.current.id
    let .ok r := Raw.Full.effectAt cur eng p f m q.live.stack | none
    if Raw.Full.spent cur b q then none else
    if eng.shape p f r.data then
    let a := encode (r.result.getD idle) r.advice
    let y := tick cur p b codes x a
    match (Raw.step cur p b r.advice q).status,r.result,y.pool.stop with
    | .running,none,.live =>
      let next ← play cur eng p f b codes idle n y r.data
      some {next with answers := a :: next.answers, history := r.data :: next.history}
    | .returned,some v,.returned _ =>
      if eng.finish p f r.data v then some ⟨y,r.data,[a],[r.data]⟩ else none
    | _,_,_ => none
    else none

variable [DecidableEq U]

def PlaybackOf (cur : Raw.Cursor C) (eng : Raw.Full.Engine S U E) (p : Program)
    (f : Func) (b : Raw.Budget) (n : Nat) (codes : Codes U) (seed : Seed)
    (idle : U) (cfg : Raw.Config C) (s : S) (out : Raw.Full.Answer C S U) : Prop :=
  let xs := supply idle out.value out.choices
  let z := final (C := C) seed out.value out.state.ticks
  out.choices ≠ [] ∧
    play cur eng p f b codes idle n (solo seed cfg) s =
      some ⟨z,out.memory,xs,out.history⟩ ∧
    run cur p b codes (solo seed cfg) xs = z

theorem playback {out : Raw.Full.Answer C S U}
    (law : Raw.Full.Lawful eng) (plain : Local cur eng p f)
    (ok : Raw.Full.drive cur eng p f b n cfg s = .success out)
    (codes : Codes U) (seed : Seed) (idle : U) :
    PlaybackOf cur eng p f b n codes seed idle cfg s out := by
  induction n generalizing cfg s out with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Full.drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i room
    have free : Raw.Full.spent cur b cfg = false := by simpa using room
    split at ok <;> try contradiction
    rename_i d effectOk
    have cmd := plain cfg s d effectOk
    obtain ⟨alone,quiet⟩ := noSwitch (cfg := cfg) law effectOk
    have hit : (solo (V := U) seed cfg).stack (solo (V := U) seed cfg).pool.current.id =
        some cfg := rfl
    split at ok <;> try contradiction
    rename_i shape
    split at ok <;> try contradiction
    · rename_i status absent
      have one := running (cur := cur) (b := b) codes seed idle cmd alone quiet rfl status
      cases rest : Raw.Full.drive cur eng p f b n (Raw.step cur p b d.advice cfg).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        obtain ⟨nonempty,played,replay⟩ := ih rest
        have more : q.choices.isEmpty = false := by
          cases h : q.choices with
          | nil => exact False.elim (nonempty h)
          | cons => rfl
        refine ⟨by simp,?_,?_⟩
        · rw [play]
          simp only [hit,Option.bind_eq_bind,Option.bind_some,effectOk,free,shape,status,absent,
            Option.getD_none,one,played,supply,more,Bool.false_eq_true,↓reduceIte]
          rfl
        · simp only [supply,more,Bool.false_eq_true,↓reduceIte,run,List.foldl_cons,one]
          exact replay
    · rename_i v status val
      split at ok <;> try contradiction
      rename_i finish
      cases ok
      have one := returned (cur := cur) (b := b) codes seed v cmd alone quiet rfl status
      refine ⟨by simp,?_,?_⟩
      · rw [play]
        simp only [hit,Option.bind_eq_bind,Option.bind_some,effectOk,free,shape,status,val,finish,
          Option.getD_some,one,Bool.false_eq_true,↓reduceIte,final,supply]
        rfl
      · exact one

#print axioms supplyLength
#print axioms playback
end Makoto.S1.Cooperative.Network.Typed
