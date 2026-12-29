import HostMixedClosed
import HostMixedCorrespondence

/-! Follow the item order in crates/ukehi/src/enumerate.rs,
    enumerate_validated_with. A declared lemma has real obligations.
    The extra proof of its instantiation at a call is local to Lean.
    Keep both, separating the call checks without changing Rust ordinals. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

open Ukehi

def internal (g : Obligation) : Bool := g.cls == .lemmaLaw

def publicBody (r : Nat × List Obligation) :=
  r.2.filter fun g => !internal g

def extra (t : Packet) := (t.functions.flatMap Prod.snd).filter internal

def lemmaDraft (g : Obligation) : Draft :=
  ((g.site,if internal g then "lemma" else word g.cls),.obligation g)

def functionDraft (g : Obligation) : Draft := ((g.site,word g.cls),.obligation g)

def lines (p : Schema.Program) (t : Packet) : List Line :=
  emit "spec_fn" (p.specFns.map fun s => name s.name) (t.specs.map (·.map draft)) ++
  emit "lemma" (p.lemmas.map fun l => name l.name) (t.lemmas.map (·.map lemmaDraft)) ++
  emit "function" ((owners p).map Prod.snd) (t.functions.map fun r =>
    (publicBody r).map functionDraft) ++
  emit "example" (p.examples.map fun e => name e.name) (t.examples.map (·.map Ukehi.outcome))

def published (t : Packet) : List Claim :=
  (t.specs.flatMap fun qs => qs.map (fun q => Claim.obligation q.obligation)) ++
  (t.lemmas.flatMap fun gs => gs.map Claim.obligation) ++
  (t.functions.flatMap fun r => (publicBody r).map Claim.obligation) ++
  (t.examples.flatMap fun xs => xs.map (fun x => Claim.example x.2))

theorem indexed {α β : Type} {xs : List α} {f : α → Option β} {ys : List β}
    (gen : xs.mapM f = some ys) : Series xs f (fun _ => True) ys := by
  induction xs generalizing ys with
  | nil =>
    cases Option.some.inj gen
    exact ⟨rfl,rfl,by simp,by simp⟩
  | cons x xs ih =>
    have eq := gen
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at eq
    obtain ⟨y,first,rest,tail,rfl⟩ := eq
    have more := ih tail
    refine ⟨gen,by simp [more.size],fun i a here => ?_,by simp⟩
    cases i with
    | zero =>
      cases Option.some.inj here
      exact ⟨y,rfl,first⟩
    | succ j => exact more.indexed j _ here

theorem splitRows (t : Packet) :
    List.Perm (extra t ++ t.functions.flatMap publicBody) (t.functions.flatMap Prod.snd) := by
  have perm := List.filter_append_perm internal (t.functions.flatMap Prod.snd)
  simpa only [extra,publicBody,List.filter_flatMap,Function.comp_def] using perm

variable {p : Schema.Program} {t : Packet}

theorem grouped (gen : generate p = some t) :
    (lines p t).map Prod.snd = published t := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at gen
  obtain ⟨_,fs,_,ss,_,ls,_,es,rfl⟩ := gen
  unfold lines published
  rw [List.map_append,List.map_append,List.map_append,
    emitClaims _ (by simp [(indexed ss).size]),emitClaims _ (by simp [(indexed ls).size]),
    emitClaims _ (by simp [owners,(indexed fs).size]),emitClaims _ (by simp [(indexed es).size])]
  simp [List.flatMap_map,Function.comp_def,draft,Ukehi.outcome,lemmaDraft,functionDraft]

#print axioms indexed
#print axioms splitRows
#print axioms grouped
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
