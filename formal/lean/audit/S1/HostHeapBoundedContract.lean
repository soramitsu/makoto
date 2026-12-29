import HostHeapBoundedReplay

/-! Check the declared return equalities on the actual result at each
    leaf. No fallback is available for an unrecognized clause. -/
namespace Makoto.S1.HostReserve.VC.Bounded
open Schema Raw Full HostLive HostBox
open Depth (Tracks)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def matchesClause (v : Full.Value) (c : Clause) : Bool :=
  match c.prop,v with
  | ⟨.Binary .Eq ⟨.Result,.Int t,_⟩ ⟨.Int lit,.Int u,_⟩,.Bool,_⟩,.node (.number i r) [] =>
    decide (t = u ∧ t = r ∧ lit.toInt? = some i)
  | ⟨.Binary .Eq ⟨.Result,.Bool,_⟩ ⟨.Bool b,.Bool,_⟩,.Bool,_⟩,.node (.bit a) [] => decide (a = b)
  | _,_ => false

def claims (f : Func) (v : Full.Value) := f.ensures.all (matchesClause v)

variable {p : Schema.Program} {f : Func} {v : Full.Value} {t : Store}
  {args : List Full.Value} {a : Input} {obs : Obs}

open Raw.Full.Goal in
theorem source [Meaning] (ok : claims f v = true) : Goal.Promises p f args t v := by
  intro c mem
  have clause := List.all_eq_true.mp ok c mem
  unfold matchesClause at clause
  split at clause <;> try contradiction
  · rename_i ty _ _ _ _ _ _ _ val
    rw [val]
    simp only [decide_eq_true_eq] at clause
    obtain ⟨rfl,rfl,lit⟩ := clause
    have scalar : isBool p (.Int ty) = false := rfl
    simp [mean,meanBinary,scalar,judgedYes,lit]
    rw [image]
    · rfl
    · simp
  · rename_i val
    rw [val]
    simp only [decide_eq_true_eq] at clause
    have scalar : isBool p .Bool = true := rfl
    simp [mean,meanBinary,scalar,judgedYes,clause]
    rw [image]
    · rfl
    · simp

def initial (a : Input) : Input :=
  ⟨a.fid,a.args,a.budget,Bound.threshold a.budget,0,Effects.World.finite [],Calls.noInput⟩

def trial (p : Schema.Program) (a : Input) :=
  program p (initial a) (fun _ _ => []) false (fun _ g => post (claims g))

theorem generated [Raw.Full.Goal.Meaning] (shut : closed p = true) (ok : trial p a = true) :
    Package.goals p a obs false (Package.promises a.args) := by
  simp only [trial,program,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  have run := ok.2
  split at run <;> try contradiction
  rename_i g z idx first
  split at run <;> try contradiction
  rename_i store prepared
  refine ⟨g,z,store,idx,first,prepared,?_⟩
  have all := VC.checked (replay (x := ⟨a.next,a.world,a.input⟩) (other := obs) shut run)
  apply VC.every.mpr
  intro oracle tape
  have fine := VC.every.mp all oracle tape
  unfold fixed at fine ⊢
  change VC.accept false (holds (post (claims g)))
    (drive machine (HostReserve.engine obs oracle) p g a.budget (Bound.threshold a.budget) z
      (attach (boot (Bound.atFuel a (Bound.threshold a.budget)) g store) tape)) at fine
  change VC.accept false (Bound.visiblePost (Package.promises a.args) p g)
    (drive machine (HostReserve.engine obs oracle) p g a.budget (Bound.threshold a.budget) z
      (attach (boot (Bound.atFuel a (Bound.threshold a.budget)) g store) tape))
  cases done : drive machine (HostReserve.engine obs oracle) p g a.budget (Bound.threshold a.budget) z
      (attach (boot (Bound.atFuel a (Bound.threshold a.budget)) g store) tape) with
  | rejected => rw [done] at fine; exact fine
  | success out =>
    rw [done] at fine
    exact source (p := p) (args := a.args) (t := out.memory.host.calls.live.store) fine

#print axioms source
#print axioms generated

end Makoto.S1.HostReserve.VC.Bounded
