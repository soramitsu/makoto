import OpenCoreTrace

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open FullTrace (Eval Work)
open Machine (Task)
open Entry (Event)

/- A continuation is interpreted by the original big-step rules.
The cases below reconstruct its leftmost pending proof backwards
from a single concrete transition. No checker result is assumed. -/
inductive Rest (p : Schema.Program) (t : State) : List Task → State → Prop where
  | done : Rest p t [] t
  | block {l f code s u es} : Eval p (.block f code s) u es → Rest p t l u →
      Rest p t (.block f code :: l) s
  | instr {l f op s u es} : Eval p (.instr f op s) u es → Rest p t l u →
      Rest p t (.instr f op :: l) s
  | restore {l f c saved args b s x k} :
      eval s none b.result = some x → slot f c.dst = some k → k.fits x →
      Rest p t l (Bridge.set saved c.dst x) → Rest p t (.restore f c saved args b :: l) s
  | stop {l f w s} : eval s none w.test = some 0 →
      Rest p t l s → Rest p t (.decideLoop f w :: l) s
  | again {l f w s u v es fs} : eval s none w.test = some 1 →
      Eval p (.block f w.body s) u es → Eval p (.instr f (.cycle w) u) v fs →
      Rest p t l v → Rest p t (.decideLoop f w :: l) s

variable {p : Schema.Program} {t : State} {c d : Config} {lab : Label} {ls : List Label}

theorem invert (edge : step p c = some (lab,d)) (later : Rest p t d.stack d.frame) :
    Rest p t c.stack c.frame := by
  rcases c with ⟨stack,s⟩
  cases stack with
  | nil => contradiction
  | cons task l =>
    cases task with
    | block f code =>
      cases code with
      | nil => cases edge; exact .block .empty later
      | cons a tail =>
        rw [step] at edge
        obtain ⟨op,read,next⟩ := Option.bind_eq_some_iff.mp edge
        cases next
        cases later with
        | instr first thenRest =>
          cases thenRest with
          | block rest final => exact .block (.next read first rest) final
    | restore f site saved args b =>
      rw [step] at edge
      obtain ⟨x,read,val⟩ := Option.bind_eq_some_iff.mp edge
      obtain ⟨k,pos,val⟩ := Option.bind_eq_some_iff.mp val
      obtain ⟨fits,eq⟩ := guard_ok val
      cases eq
      exact .restore read pos fits later
    | decideLoop f w =>
      rw [step] at edge
      obtain ⟨x,read,val⟩ := Option.bind_eq_some_iff.mp edge
      split at val
      · rename_i eq
        subst x
        cases val
        exact .stop read later
      · obtain ⟨one,eq⟩ := guard_ok val
        subst x
        cases eq
        cases later with
        | block first thenRest =>
          cases thenRest with
          | instr more last => exact .again read first more last
    | instr f op =>
      cases op with
      | cycle w =>
        cases edge
        cases later with
        | block head next =>
          cases next with
          | stop zero final => exact .instr (.stop head zero) final
          | again one body more final => exact .instr (.again head one body more) final
      | basic action =>
        cases action with
        | inr site =>
          rw [step] at edge
          obtain ⟨args,read,val⟩ := Option.bind_eq_some_iff.mp edge
          obtain ⟨g,pos,val⟩ := Option.bind_eq_some_iff.mp val
          obtain ⟨b,seen,val⟩ := Option.bind_eq_some_iff.mp val
          cases val
          cases later with
          | block inner next =>
            cases next with
            | restore value slot fits last =>
              exact .instr (.invoke read pos seen inner value slot fits) last
        | inl act =>
          cases act with
          | write i k e a b =>
            rw [step] at edge
            obtain ⟨x,read,val⟩ := Option.bind_eq_some_iff.mp edge
            obtain ⟨fits,eq⟩ := guard_ok val
            cases eq
            exact .instr (.store read fits) later
          | check e =>
            rw [step] at edge
            obtain ⟨x,read,val⟩ := Option.bind_eq_some_iff.mp edge
            obtain ⟨one,eq⟩ := guard_ok val
            subst x
            cases eq
            exact .instr (.test read) later
          | branch e yes no =>
            rw [step] at edge
            obtain ⟨x,read,val⟩ := Option.bind_eq_some_iff.mp edge
            obtain ⟨bit,eq⟩ := guard_ok val
            cases eq
            cases later with
            | block chosen last => exact .instr (.take read bit chosen) last

theorem restore (path : Steps p c ls d) (last : Rest p t d.stack d.frame) :
    Rest p t c.stack c.frame := by
  induction path with
  | nil => exact last
  | cons edge _ ih => exact invert edge (ih last)

theorem reverseTrace {w : Work} (path : Steps p (Machine.start w []) ls ⟨[],t⟩) :
    ∃ es, Eval p w t es ∧ Balanced ls es := by
  have h := restore path (t := t) .done
  have ev : ∃ es, Eval p w t es := by
    cases w with
    | block f code s =>
      cases h with
      | block run final => cases final; exact ⟨_,run⟩
    | instr f op s =>
      cases h with
      | instr run final => cases final; exact ⟨_,run⟩
  obtain ⟨es,run⟩ := ev
  obtain ⟨ks,full,pair⟩ := nested run []
  cases (uniqueTrace path rfl full).1
  exact ⟨_,run,pair⟩

theorem semantic (p : Schema.Program) (w : Work) (u : State) :
    (∃ es, Eval p w u es) ↔ ∃ ls, Steps p (Machine.start w []) ls ⟨[],u⟩ :=
  ⟨fun ⟨_,run⟩ => (nested run []).imp fun _ h => h.1,
    fun ⟨_,path⟩ => (reverseTrace path).imp fun _ h => h.1⟩

theorem returns_iff (p : Schema.Program) (i : Nat) (xs : List Int) (w : Work)
    (u : State) (v : Result) :
    (∃ g, Makoto.S1.Run (translate p xs) (execute p i xs) (Machine.start w []) ⟨[],u⟩ (.ret v) g)
      ↔ (∃ es, Eval p w u es) ∧ v = result p i ⟨[],u⟩ := by
  rw [observe,semantic]
  constructor
  · rintro ⟨⟨_,path⟩,_,same⟩
    exact ⟨(recover path).imp fun _ h => h.1,same⟩
  · rintro ⟨⟨_,path⟩,same⟩
    exact ⟨⟨_,forget path⟩,rfl,same⟩

#print axioms invert
#print axioms restore
#print axioms reverseTrace
#print axioms semantic
#print axioms returns_iff
end Makoto.S1.CoreVC.Native.OpenCore
