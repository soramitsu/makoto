import WindowsDomainContract
import WindowsDomainReplay

/-! Close the finite call domain only when the checked program
    cannot read a byte. A single supplied transcript then works
    unchanged on every stream. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation (Request)

def verify (bs : List UInt8) (q : Request) (limit : Nat) (es : List Evidence) : Option Plan := do
  let k ← replay bs q limit es
  guard (Stdin.quiet k.core)
  return k

variable {bs : List UInt8} {q : Request} {limit : Nat} {k : Plan}
    {ys : List Tuple} {es : List Evidence}

theorem collectInput (shut : Stdin.quiet k.core = true) (i : Calls.Oracle) :
    collect k {q with input := i} false = collect k q false := by
  funext xs
  cases ok : row k q xs with
  | none =>
    have missing : row k {q with input := i} xs = none := by
      cases new : row k {q with input := i} xs with
      | none => rfl
      | some a =>
        have back : row k q xs = some (onInput a q.input) := rowInput shut new q.input
        rw [ok] at back
        contradiction
    simp [collect,missing,ok]
  | some a => simp [collect,ok,rowInput shut ok i,onInput,guard]

theorem recordInput (shut : Stdin.quiet k.core = true)
    (ok : ys.mapM (collect k q false) = some es) (i : Calls.Oracle) :
    ys.mapM (collect k {q with input := i} false) = some es := by
  rw [collectInput shut i]
  exact ok

theorem verified : verify bs q limit es = some k ↔
    prepare bs q.depth limit = some k ∧ Stdin.quiet k.core = true ∧ record k q = some es ∧
      Correct bs q k := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨k,valid,_,quiet,rfl⟩
    obtain ⟨ok,printed⟩ := replayIff.mp valid
    have built := (checked.mp ok).1
    exact ⟨built,quiet,printed,sound built quiet ((generatedAll built).mp ok)⟩
  rintro ⟨built,quiet,printed,c⟩
  have ok := (generatedAll built).mpr (complete built c)
  exact ⟨k,replayIff.mpr ⟨ok,printed⟩,(),quiet,rfl⟩

theorem allStreams (ok : verify bs q limit es = some k) (i : Calls.Oracle) :
    replay bs {q with input := i} limit es = some k := by
  obtain ⟨built,quiet,printed,c⟩ := verified.mp ok
  have pass := (generatedAll built).mpr (complete built c)
  exact replayIff.mpr ⟨(checkInput quiet i).mpr pass,recordInput quiet printed i⟩

theorem fromBytes (built : prepare bs q.depth limit = some k)
    (quiet : Stdin.quiet k.core = true) :
    AllGoals bs q k ↔ ∃ es, verify bs q limit es = some k := by
  constructor
  · intro all
    obtain ⟨es,r⟩ := replayComplete ((generatedAll built).mpr all)
    exact ⟨es,verified.mpr ⟨built,quiet,(replayIff.mp r).2,sound built quiet all⟩⟩
  rintro ⟨es,hit⟩
  exact complete built (verified.mp hit).2.2.2

#print axioms collectInput
#print axioms recordInput
#print axioms verified
#print axioms allStreams
#print axioms fromBytes
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
