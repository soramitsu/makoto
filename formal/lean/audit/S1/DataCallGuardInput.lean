import DataCallGuardVerify

/-! The call rule is independent of the reader's input stream. Recover
    an enclosing source body and a borrowed-place check at each visit,
    then classify a limit when driver fuel exceeds the starting rank. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Guard

variable {p : Program} {f : Func} {args : List Value} {fid n depth : Nat}
    {code : Block} {b : Budget} {bytes : List UInt8} {input : Oracle}

def Prepared (p : Program) : Prop :=
  accepts Mixed.rule p = true ∧
  ∀ fid args b f c m input, Begins p fid args b f c m →
    Obliged Mixed.needs p f b c (boot f fid m b input)

theorem prepareAll (passed : checkedCore bytes depth = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Prepared p := by
  simp only [checkedCore,Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at passed
  obtain ⟨_,read,_,ok,rfl⟩ := passed
  obtain ⟨accepted,matched⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨sites,_,covered,cert⟩ := checked (Scan.declared matched) (valid ok)
  exact ⟨uniqueAt read,accepted,fun _ _ _ _ _ _ _ begins =>
    required accepted covered cert begins⟩

theorem streamed (passed : checkedCore bytes depth = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f args) (input : Oracle) :
    (∃ out, enter p fid args b n input = .success out ∧
      Ensures p fid args b n out input ∧ Lengths p f args out) ∨
    ∃ why i ticks, enter p fid args b n input = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  obtain ⟨_,ok,law⟩ := prepareAll passed
  have side := law fid args b f
  rcases outcome (b := b) (n := n) Mixed.lends ok index body good
      (fun c m => side c m input) with ⟨out,done⟩ | bad
  · obtain ⟨g,c,m,begins,_⟩ := Calls.opened done
    cases Option.some.inj (begins.2.1.symm.trans index)
    exact .inl ⟨out,done,ensured done,lengths Mixed.lends ok begins (side c m input begins) done⟩
  · exact .inr bad

theorem limited {site ticks : Nat}
    (passed : checkedCore bytes depth = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f args) (room : 0 < b.depth)
    (fuel : rank b (⟨start machine fid code,[],0⟩ : Config Window) < n)
    (stop : enter p fid args b n input = .rejected .limit site ticks) :
    ∃ k c m z t, Begins p fid args b f c m ∧
      Live machine engine p f b k c (boot f fid m b input) z t ∧
      (spent machine b z = true ∨ (step machine p b {} z).status = .abort .depth) := by
  obtain ⟨_,ok,law⟩ := prepareAll passed
  rcases decided Mixed.lends ok index body good
      (fun c m => law fid args b f c m input) room fuel stop with known | due
  · simp at known
  obtain ⟨k,c,m,z,t,begins,path,_,hit⟩ := due
  exact ⟨k,c,m,z,t,begins,path,hit⟩

#print axioms prepareAll
#print axioms streamed
#print axioms limited
end Guard
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
