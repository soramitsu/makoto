import WovenRun
import WovenOrder

/-! Bind the execution to the two allocator/helper pairs in the decoded
program. The recovered caller supplies the loop slots and bounds. -/
namespace Makoto.S1.Woven
open Forest (callSites binding)

variable {q : Shape} {p : Schema.Program}

theorem decoded_caller (h : interpret p = some q) : (p.fns[6]?).bind caller = some q := by
  have read := (checked h).1
  unfold inspect at read
  simp only [Bind.bind,Option.bind_eq_some_iff] at read
  obtain ⟨_,_,_,_,fill,at6,d,args,_,_,_,_,_,_,_,_,result⟩ := read
  cases result
  exact Option.bind_eq_some_iff.mpr ⟨fill,at6,args⟩

def replay (p : Schema.Program) (q : Shape) (oracle : Heap.Oracle) (fuel : Nat) : Forest.Action :=
  fun s c => do
    let [a,b,d,e] := callSites p | none
    let first ← binding p a
    let next ← binding p d
    let one ← Mixed.atCall p b
    let two ← Mixed.atCall p e
    let x ← first.dst
    let y ← next.dst
    q.nested (q.body (attempt q p oracle a.site x (q.n+14) first one)
      (attempt q p oracle d.site y (q.n+15) next two)) fuel s c

theorem replay_eq (link : Connected q p) : replay p q = q.run p := by
  unfold Connected Shape.plans pair at link
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil] at link
  obtain ⟨a,rest,sites,first,tail⟩ := List.map_eq_cons_iff.mp link
  obtain ⟨b,rest',sites',second,tail'⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨d,rest'',sites'',third,tail''⟩ := List.map_eq_cons_iff.mp tail'
  obtain ⟨e,last,fourth⟩ := List.map_eq_singleton_iff.mp tail''
  obtain ⟨sa,ba⟩ := Prod.mk.inj first
  obtain ⟨_,bb⟩ := Prod.mk.inj second
  obtain ⟨sd,bd⟩ := Prod.mk.inj third
  obtain ⟨_,be⟩ := Prod.mk.inj fourth
  have call := Forest.ordinary_binding bb (by change (5 : Nat) ≠ 8; decide)
  have call' := Forest.ordinary_binding be (by change (5 : Nat) ≠ 8; decide)
  funext oracle fuel s c
  simp only [replay,sites,sites',sites'',last,ba,bd,call,call',sa,sd,Shape.run,Shape.runBody,
    Forest.allocPlan,Bind.bind,Option.bind]

end Makoto.S1.Woven
