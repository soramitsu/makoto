import HostHeapBridge
import HostFiniteFiles

/-! The two verification condition systems agree on this class of
    declarations. Success also leaves the allocator untouched. -/
namespace Makoto.S1.HostReserve.Bridge
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}
  {s : Machine.Memory obs} {o : Oracle} {next : Nat} {stock : List Nat}

variable {limit : Bool} {Q : Machine.Goal C} {z : VC.State}
  {a : VC.Input} {post : Machine.VC.Contract}

def keep (next : Nat) (stock : List Nat) (Q : Machine.Goal C) : VC.Goal C :=
  fun c t v => Q c t.calls t.world v ∧ t.next = next ∧ t.stock = stock

theorem conditions (ok : absent p = true) :
    VC.generate cur p f obs b limit (keep z.next z.stock Q) n c z ↔
      Machine.VC.generate cur p f obs b limit Q n c z.calls z.world := by
  rw [VC.every,Machine.VC.equivalent]
  have agree (o : Oracle) (rs : Machine.Tape obs) :
      VC.fixed cur p f b limit (keep z.next z.stock Q) n o rs c z ↔
      Machine.VC.accept limit Q
        (drive cur (Machine.engine obs) p f b n c ⟨z.calls,z.world,rs⟩) := by
    rw [VC.fixed]
    change VC.accept limit (keep z.next z.stock Q)
      (drive cur (HostReserve.engine obs o) p f b n c
        (add z.next z.stock ⟨z.calls,z.world,rs⟩)) ↔ _
    rw [exactRun ok]
    cases drive cur (Machine.engine obs) p f b n c ⟨z.calls,z.world,rs⟩ <;>
      simp [liftResult,VC.accept,Machine.VC.accept,keep,VC.snapshot,add]
  exact ⟨fun h rs => (agree (fun _ => false) rs).mp (h _ rs),
    fun h o rs => (agree o rs).mpr (h rs)⟩

def unchanged (a : VC.Input) (post : Machine.VC.Contract) : VC.Contract :=
  fun p f c t v => ∃ store, Calls.prepare p f a.args = some store ∧
    keep a.next (VC.boot a f store).stock (post p f) c t v

theorem entryIff (ok : absent p = true) :
    VC.conditions p a obs limit (unchanged a post) ↔
      Machine.VC.conditions p a.fid a.args a.input obs a.world a.budget a.fuel limit post := by
  have init (f : Func) (c : Raw.Config Raw.Window) (store : Store)
      (idx : p.fns[a.fid]? = some f) (start : Raw.beginAt Raw.machine p a.fid = some c)
      (prepared : Calls.prepare p f a.args = some store) :
      Machine.VC.initial p a.fid a.args = some (f,c,store) ∧
      unchanged a post p f = keep (VC.boot a f store).next (VC.boot a f store).stock (post p f) := by
    refine ⟨by simp [Machine.VC.initial,idx,start,prepared],?_⟩
    funext z t v
    simp [unchanged,prepared,VC.boot]
  constructor
  · rintro ⟨depth,f,c,store,idx,start,prepared,gen⟩
    obtain ⟨first,eq⟩ := init f c store idx start prepared
    refine ⟨depth,?_⟩
    rw [first]
    rw [eq] at gen
    exact (conditions ok).mp gen
  · rintro ⟨depth,gen⟩
    cases read : Machine.VC.initial p a.fid a.args with
    | none => rw [read] at gen; contradiction
    | some z =>
      obtain ⟨f,c,store⟩ := z
      rw [read] at gen
      simp only [Machine.VC.initial,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
      obtain ⟨f,idx,c,start,store,prepared,rfl,rfl,rfl⟩ := read
      refine ⟨depth,f,c,store,idx,start,prepared,?_⟩
      rw [(init f c store idx start prepared).2]
      exact (conditions ok).mpr gen

def judge (check : Schema.Program → VC.Input → Obs → Bool → VC.Contract → Prop)
    (next : Nat) : Machine.VC.Judgment :=
  fun p i args input obs w b n limit post =>
    let a : VC.Input := ⟨i,args,b,n,next,w,input⟩
    check p a obs limit (unchanged a post)

theorem ofConditions [Raw.Full.Goal.Meaning] (next : Nat) (ok : absent p = true)
    (proof : Machine.VC.Finite.settled Machine.VC.conditions p) :
    Machine.VC.Finite.settled (judge VC.conditions next) p ∧
      Machine.VC.Finite.settled (judge VC.satisfies next) p := by
  have same : judge VC.conditions next p = Machine.VC.conditions p := by
    funext i args input obs w b n limit post
    exact propext (entryIff (a := ⟨i,args,b,n,next,w,input⟩) ok)
  have eq : judge VC.satisfies next p = judge VC.conditions next p := by
    funext i args input obs w b n limit post
    exact propext VC.functionIff.symm
  constructor
  · unfold Machine.VC.Finite.settled at *
    rwa [same]
  · unfold Machine.VC.Finite.settled at *
    rwa [eq,same]

theorem certified [Raw.Full.Goal.Meaning] {bytes : Raw.Full.Goal.Cert.Bytes}
    {rows : List (List Raw.Full.Goal.Cert.Bytes)} (next : Nat)
    (read : Machine.VC.Finite.verifyFiles bytes rows = some p) (ok : absent p = true) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
      Machine.VC.Finite.settled (judge VC.conditions next) p ∧
      Machine.VC.Finite.settled (judge VC.satisfies next) p := by
  obtain ⟨unique,_,_,_,_,proof,_⟩ := Machine.VC.Finite.certified read
  exact ⟨unique,ofConditions next ok proof⟩

#print axioms conditions
#print axioms entryIff
#print axioms certified
end Makoto.S1.HostReserve.Bridge
