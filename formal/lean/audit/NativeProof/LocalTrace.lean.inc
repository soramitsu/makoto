import LocalPorts
import LocalEdges
import LocalKeys

/-!
Match every observed row against the generated route. The route check
compares each copy to its root, requires continuity between successive
uses of one object, and checks the live arena at every observed use.
-/
namespace NativeProof.LocalTrace
open LocalPorts (Samples Data Bound argument value references)
open LocalPlan (Row plan)
open LocalRoute (program)
open Arena (State Event Good run empty)
open ArenaTrace (Groups)
open PlainTrace (Frame)
open TransferOrigin (Stream)

abbrev Points (table : Nat) (s : State) (es : List Event) (r : Row) (ops : Data) (xs : Samples) :=
  (program r).length = xs.length ∧
  ∀ z ∈ (program r).zip xs,
    z.1.site = z.2.site ∧ z.1.tick = z.2.tick ∧ z.1.ordinal = z.2.ordinal ∧
    z.2.words = z.1.wires.map (fun w => value xs ops w.origin) ∧
    LocalLive.test table s es (z.1.owners r) z.2 = true

def test (s : State) (es : List Event) (r : Row) (f : Frame) (ops : Data) (xs : Samples) :=
  decide (Bound r f ops xs ∧ Points f.table s es r ops xs) && references [] (program r) xs

def walk (s : State) : List Row → Groups → List Frame → Stream → List Samples → Bool
  | [], [], [], [], [] => true
  | r :: rs, es :: calls, f :: frames, ops :: ts, xs :: ls =>
    test s es r f ops xs &&
    match run s es with
    | none => false
    | some next => walk next rs calls frames ts ls
  | _, _, _, _, _ => false

def check := walk empty plan

variable {s : State} {es : List Event} {calls : Groups} {rs : List Row}
  {r : Row} {fs : List Frame} {f : Frame} {ops : Data} {ts : Stream}
  {ls : List Samples} {xs : Samples} {n : Nat}

structure Reached (s : State) (es : List Event) (r : Row) (f : Frame)
    (ops : Data) (xs : Samples) : Prop where
  good : Good s
  ports : Bound r f ops xs
  points : Points f.table s es r ops xs
  references : LocalPorts.references [] (program r) xs = true
  live : LocalEdges.Valid f.table s es r xs
  copies : LocalEdges.Verified f.table s es r xs

theorem one (ok : Good s) (mem : r ∈ plan) (accepted : test s es r f ops xs = true) :
    Reached s es r f ops xs := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨ports, points⟩, refs⟩ := accepted
  have live : LocalEdges.Valid f.table s es r xs := by
    refine ⟨points.1, ?_⟩
    intro z h
    obtain ⟨site, tick, ordinal, _, active⟩ := points.2 z h
    exact ⟨site, tick, ordinal, LocalLive.verify ok active⟩
  exact ⟨ok, ports, points, refs, live, LocalEdges.verify mem live⟩

theorem atCall (ok : Good s) (checked : walk s rs calls fs ts ls = true) (dest : ts[n]? = some ops) :
    ∃ r es f xs mid, rs[n]? = some r ∧ calls[n]? = some es ∧ fs[n]? = some f ∧ ls[n]? = some xs ∧
      run s (calls.take n).flatten = some mid ∧ Good mid ∧ test mid es r f ops xs = true := by
  induction rs generalizing n s calls fs ts ls with
  | nil => cases calls <;> cases fs <;> cases ts <;> cases ls <;> simp_all [walk]
  | cons r rs ih =>
    cases calls with
    | nil => contradiction
    | cons es calls =>
      cases fs with
      | nil => contradiction
      | cons f fs =>
        cases ts with
        | nil => contradiction
        | cons data ts =>
          cases ls with
          | nil => contradiction
          | cons xs ls =>
            cases first : run s es with
            | none => simp [walk, first] at checked
            | some next =>
              simp only [walk, first, Bool.and_eq_true] at checked
              cases n with
              | zero =>
                cases Option.some.inj dest
                exact ⟨r, es, f, xs, s, rfl, rfl, rfl, rfl, rfl, ok, checked.1⟩
              | succ n =>
                obtain ⟨a,b,c,d,m,h1,h2,h3,h4,ran,good,yes⟩ :=
                  ih (n := n) (Arena.safe ok first) checked.2 dest
                refine ⟨a,b,c,d,m,h1,h2,h3,h4,?_,good,yes⟩
                rw [List.take_succ_cons, List.flatten_cons, Arena.append, first, Option.bind_some, ran]

def Verified (calls : Groups) (fs : List Frame) (ts : Stream) (ls : List Samples) : Prop :=
  ∀ n ops, ts[n]? = some ops →
    ∃ r es f xs mid, plan[n]? = some r ∧ calls[n]? = some es ∧ fs[n]? = some f ∧ ls[n]? = some xs ∧
      run empty (calls.take n).flatten = some mid ∧ Reached mid es r f ops xs

theorem verify (ok : check calls fs ts ls = true) : Verified calls fs ts ls := by
  intro i data atRow
  obtain ⟨r,events,f,xs,mid,h1,h2,h3,h4,ran,good,yes⟩ := atCall Arena.initial ok atRow
  exact ⟨r,events,f,xs,mid,h1,h2,h3,h4,ran,one good (List.mem_of_getElem? h1) yes⟩

theorem appends (checked : Verified calls fs ts ls) : LocalKeys.Appends ts (ls.map argument) := by
  intro i j data a atRow atOp kind
  obtain ⟨_,_,_,xs,_,_,_,_,h,_,seen⟩ := checked i data atRow
  have hit := seen.ports.2.2.2.2.1 a (List.mem_of_getElem? atOp)
  refine ⟨(argument xs).1, (argument xs).2, ?_, (hit.1 kind).2⟩
  simp [h]

run_cmd do
  checkNativeProofAxioms ``one
  checkNativeProofAxioms ``atCall
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``appends

end NativeProof.LocalTrace
