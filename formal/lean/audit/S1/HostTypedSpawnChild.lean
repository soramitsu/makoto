import HostTypedSpawnStore

/-! Recover the ordinary typed entry and exact owner inventory of the child.
    Every value parameter is complete. Neither a view nor an exclusive loan
    can be introduced by a child invocation. -/
namespace Makoto.S1.Cooperative.Network.Typed.Spawn
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 8192

variable {p : Schema.Program} {fid : Nat} {g : Func} {args : List Raw.Full.Value}
    {t : Store} {b : Raw.Budget} {n : Nat} {input : Calls.Oracle} {out : Calls.Good}

structure Child (p : Schema.Program) (fid : Nat) (g : Func) (args : List Raw.Full.Value)
    (t : Store) : Prop where
  index : p.fns[fid]? = some g
  declared : Calls.declared p g = true
  value : ∀ q ∈ g.params, q.mode = .Value
  views : Calls.viewsOf g = []
  loans : Calls.mutsOf g = []
  prepared : Calls.prepare p g args = some t
  typed : Raw.Full.typed p g t = true
  locals : t = ⟨args ++ List.replicate (g.locals.length - args.length) Raw.Full.empty,[],[]⟩
  good : Static.Admissible p g args
  books : ∀ b input, Calls.engine.books (Calls.boot g fid t b input) =
    args.flatMap Raw.Full.Value.owners

theorem child (idx : p.fns[fid]? = some g) (decl : Calls.declared p g = true)
    (ok : Raw.Full.init p g args = some t) : Child p fid g args t := by
  have value := Calls.initPlain ok
  have views : Calls.viewsOf g = [] := Calls.noParams value (by decide)
  have loans : Calls.mutsOf g = [] := Calls.noParams value (by decide)
  have prep : Calls.prepare p g args = some t := (Calls.prepareSame value).trans ok
  obtain ⟨start,count,_,live,unique,shape⟩ := Calls.prepared prep
  refine ⟨idx,decl,value,views,loans,prep,shape,start,⟨count,?_,live,unique⟩,?_⟩
  · intro i v d arg localAt
    have slot : t.locals[i]? = some v := by
      have high := (List.getElem?_eq_some_iff.mp arg).choose
      rw [start]
      exact (List.getElem?_append_left high).trans arg
    have fits := Static.zipAll.mp (Bool.and_eq_true_iff.mp shape).2 i v d slot localAt
    simp only [Calls.declared,Bool.and_eq_true] at decl
    have bound := List.all_eq_true.mp decl.1.1.2 (d,i)
      (List.mk_mem_zipIdx_iff_getElem?.mpr localAt)
    exact Static.slotFits (Bool.and_eq_true_iff.mp bound).1
      (Static.complete (Static.fitsHas fits) (live v (List.mem_of_getElem? arg)))
  · intro budget oracle
    rw [(Calls.bootFirst prep).1,views,Calls.seenAll]

theorem Child.returned (h : Child p fid g args t)
    (ok : Calls.enter p fid args b n input = .success out) :
    out.value.live = true ∧ fits p false 64 g.ret out.value = true ∧
    (out.value.owners ++ Calls.engine.books out.memory).Perm
      (args.flatMap Raw.Full.Value.owners) ∧
    (out.value.owners ++ Calls.engine.books out.memory).Nodup := by
  obtain ⟨f,_,_,r,begins,_,final,_,_,live,typed,_,_,_,owners,distinct⟩ := Calls.ensured ok
  cases Option.some.inj (h.index.symm.trans begins.2.1)
  have books : Calls.engine.books out.memory = r.retired ++ Calls.seen (Calls.viewsOf g) 0 r.locals :=
    (congrArg Calls.engine.books final).trans Calls.bootBooks
  rw [books,← Calls.seenAll (n := 0),← h.views]
  exact ⟨live,typed,owners,distinct⟩

#print axioms child
#print axioms Child.returned
end Makoto.S1.Cooperative.Network.Typed.Spawn
