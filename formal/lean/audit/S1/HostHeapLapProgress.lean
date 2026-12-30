import HostHeapLapLimit

/-! Arbitrary step and fuel bounds for a checked direct-call loop.
    Increase both bounds just for the proof. An execution still at
    the header after more ticks than the original fuel has a known
    cutoff. A completed one has a typed result. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {req : HostBox.Request obs}
    {bytes : List UInt8} {l : Raw.Loop} {a : Plan} {depth patience : Nat}
    {c : Config Window} {store : Store}

def extend (req : HostBox.Request obs) (a : Plan) : HostBox.Request obs :=
  {req with
    fuel := req.fuel + (2 + (req.fuel+1)*a.moves)
    budget := {req.budget with steps := req.budget.steps + (2 + (req.fuel+1)*a.ticks)}}

theorem enough (cap : 1 + a.depth ≤ req.budget.depth) :
    Budgeted (extend req a) a (req.fuel+1) :=
  ⟨Nat.le_add_left _ _,cap,Nat.le_add_left _ _⟩

theorem stock (req : HostBox.Request obs) (a : Plan) (f : Func) (store : Store) :
    ∃ tail, HostBox.start (extend req a) f store =
      VC.Bound.grow (HostBox.start req f store) tail := by
  let base := (HostBox.visible (Calls.boot f req.fid store req.budget req.input)).foldr Nat.max 0 + 1
  refine ⟨List.range' (base + req.fuel) (2 + (req.fuel+1)*a.moves),?_⟩
  simp only [HostBox.start,HostBox.initial,extend,VC.Bound.grow,List.range'_append_1,base,Calls.boot]

theorem progress (read : Raw.decodeAll bytes = some p) (index : p.fns[req.fid]? = some f)
    (ok : check p f depth patience = some (l,a)) (args : Static.Admissible p f req.args)
    (cap : 1 + a.depth ≤ req.budget.depth)
    (init : Raw.beginAt machine p req.fid = some c)
    (prep : Calls.prepare p f req.args = some store) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs req.oracle)
      p f req.budget req.fuel c (HostBox.start req f store)) := by
  let big := extend req a
  obtain ⟨_,other,entry,start,prepared,result⟩ := fromBytes read (req := big) index ok args (enough cap)
  cases Option.some.inj (init.symm.trans start)
  cases Option.some.inj (prep.symm.trans prepared)
  have positive : big.budget.depth ≠ 0 := by change req.budget.depth ≠ 0;omega
  have opening : HostReserve.entry bytes big =
      drive machine (HostReserve.engine obs req.oracle) p f big.budget big.fuel c
        (HostBox.start big f store) := by
    change Raw.beginAt machine p big.fid = _ at init
    change p.fns[big.fid]? = _ at index
    change Calls.prepare p f big.args = _ at prep
    simp only [HostReserve.entry,read,HostReserve.enter,positive,if_false,index,init,prep]
    rfl
  have time : req.budget.steps ≤ big.budget.steps := Nat.le_add_right _ _
  have size : req.fuel ≤ (HostBox.start req f store).stock.length :=
    Nat.le_of_eq List.length_range'.symm
  obtain ⟨tail,eq⟩ := stock req a f store
  change HostBox.start big f store = _ at eq
  rcases result with done | pending
  · obtain ⟨out,hit,_,_,_,_,typed,_⟩ := done
    apply restrict (extra := tail) (m := big.fuel) time rfl size (Nat.le_add_right _ _)
    rw [← eq,← opening,hit]
    exact typed
  obtain ⟨t,tick,moves,x,long,_,_,_,_,ran,_⟩ := pending
  have zero : c.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at init
    obtain ⟨_,_,_,_,rfl⟩ := init
    rfl
  obtain ⟨site,at',hit⟩ := cutoff (m := req.fuel) ran (by
    change c.ticks + req.fuel ≤ tick
    omega)
  change drive machine (HostReserve.engine obs req.oracle) p f big.budget req.fuel c
    (HostBox.start big f store) = _ at hit
  apply restrict (extra := tail) time rfl size (Nat.le_refl _)
  rw [← eq,hit]
  exact ⟨rfl,rfl⟩

#print axioms enough
#print axioms stock
#print axioms progress
end Makoto.S1.HostReserve.StaticBox.Lap
