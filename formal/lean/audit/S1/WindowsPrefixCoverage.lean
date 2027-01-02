import WindowsPrefixTable

/-! Each input stream selects one complete argument transcript. That
    transcript replays on the full stream with no restriction on the
    suffix. All translated obligations keep their original positions. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan prepare)
open Invocation (Request)

variable {bs : List UInt8} {q : Request} {k : Plan} {limit width cap : Nat}
    {e : Evidence} {es : List Evidence} {args : List Domain.Tuple}
    {rows : List Domain.Evidence} {i : Calls.Oracle}

theorem transfer (ok : args.mapM (sample k q width true) = some rows)
    (same : Agree width q.input i) :
    args.mapM (Domain.collect k {q with input := i} true) = some rows := by
  induction args generalizing rows with
  | nil => simp only [List.mapM_nil] at ok ⊢; exact ok
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok ⊢
    obtain ⟨head,hit,tail,rest,rfl⟩ := ok
    have got := sampleInput hit same
    exact ⟨head,got,tail,ih rest,rfl⟩

theorem indexed (ok : verify bs q limit width cap es = some k) :
    es.map Evidence.bytes = words width ∧ (es.map Evidence.bytes).Nodup ∧
      es.length = 257^width ∧ es.length ≤ cap ∧
      ∀ e ∈ es, issue k q width true e.bytes = some e := by
  obtain ⟨fit,made⟩ := built.mp (verified.mp ok).2
  obtain ⟨keys,each⟩ := indices (emit := issue k q width true) (key := Evidence.bytes) (fun _ _ h => (issued.mp h).1) made
  have len : es.length = 257^width := by
    have eq := congrArg List.length keys
    simpa only [List.length_map,countWords] using eq
  exact ⟨keys,keys.symm ▸ distinct width,len,len ▸ fit,each⟩

theorem exactReplay (ok : verify bs q limit width cap es = some k)
    (mem : e ∈ es) (same : Agree width (oracle e.bytes) i) :
    Domain.replay bs {q with input := i} limit e.rows = some k := by
  have ready := (verified.mp ok).1
  have table := (issued.mp ((indexed ok).2.2.2.2 e mem)).2
  have hit := transfer table (i := i) same
  simp only [Domain.replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq]
  exact ⟨k,ready,e.rows,hit,(),rfl,rfl⟩

theorem agreement {xs ys : Word} (hx : xs.length = width) (hy : ys.length = width)
    (a : Agree width (oracle xs) i) (b : Agree width (oracle ys) i) : xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro j left right
  have hj := Nat.lt_of_lt_of_eq left hx
  have eq := (a j hj).trans (b j hj).symm
  simpa [oracle,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right] using eq

theorem coverage (ok : verify bs q limit width cap es = some k) (i : Calls.Oracle) :
    ∃ e ∈ es, Agree width (oracle e.bytes) i ∧
      (∀ d ∈ es, Agree width (oracle d.bytes) i → d = e) ∧
      Domain.replay bs {q with input := i} limit e.rows = some k := by
  obtain ⟨keys,_,_,_,each⟩ := indexed ok
  obtain ⟨xs,mem,same⟩ := represents width i
  rw [← keys] at mem
  obtain ⟨e,here,rfl⟩ := List.mem_map.mp mem
  refine ⟨e,here,same,?_,exactReplay ok here same⟩
  intro d there other
  have len : ∀ u ∈ es, u.bytes.length = width := by
    intro u hu
    apply (included _ _).mp
    rw [← keys]
    exact List.mem_map_of_mem hu
  have eq := agreement (len d there) (len e here) other same
  have first := each d there
  rw [eq] at first
  exact Option.some.inj (first.symm.trans (each e here))

#print axioms transfer
#print axioms indexed
#print axioms exactReplay
#print axioms agreement
#print axioms coverage
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
