import BranchOperandsObserved

/-! Check the complete key set of the branch tables. Each side supplies
its own expressions. Every selected program is compared with the plan
from the previously checked decoder, without specialising the PC. -/
namespace NiuePay.BranchOperands
open SailFields (Call)
open SailControl (Plan)
open Trajectory (inflate)
open Trajectory.Dispatch (Origin)
open Observed (rows)
open RetailDecode (Registers Effect Memory)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000

def select (o : Origin) (x : Program × Program) := if CarryBody.compiled o then x.2 else x.1

def lookup (o : Origin) (req : Call) : Option Program :=
  ((rows req.1).find? (fun x => x.1 == req.2)).map fun x => select o x.2

theorem tables (o : Origin) (pc tag : Nat) (small : tag ≤ 5) :
    (rows tag).map Prod.fst = (Effects.entries tag).map Prod.fst ∧
    (rows tag).map (fun x => plan pc (select o x.2)) =
    (rows tag).map (fun x => Body.branches pc (tag,x.1)) := by
  have h : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases o <;> exact ⟨rfl,rfl⟩

theorem bound {req : Call} {pc : Nat} {p : Plan} {t : Effects.Tree}
    (act : Body.action pc req = some (.branch p)) (hit : Effects.lookup req = some t)
    (o : Origin) :
    ∃ u, lookup o req = some u ∧ plan pc u = some p ∧ BranchCalls.tree p = t := by
  obtain ⟨small,bp⟩ := BranchCalls.raw _ _ _ act
  obtain ⟨keys,eq⟩ := tables o pc req.1 small
  obtain ⟨x,found,_⟩ := Option.map_eq_some_iff.mp hit
  have fx := List.find?_some found
  have key : x.1 = req.2 := beq_iff_eq.mp fx
  have present : req.2 ∈ (rows req.1).map Prod.fst := by
    rw [keys]
    exact List.mem_map.mpr ⟨x,List.mem_of_find?_eq_some found,key⟩
  obtain ⟨y,m,ykey⟩ := List.mem_map.mp present
  have has : ((rows req.1).find? (fun x => x.1 == req.2)).isSome :=
    List.find?_isSome.mpr ⟨y,m,beq_iff_eq.mpr ykey⟩
  obtain ⟨z,seen⟩ := Option.isSome_iff_exists.mp has
  have fz := List.find?_some seen
  have zk : z.1 = req.2 := beq_iff_eq.mp fz
  have row := List.map_inj_left.mp eq z (List.mem_of_find?_eq_some seen)
  rw [zk,show (req.1,req.2) = req by rfl,bp] at row
  exact ⟨_,by simp only [lookup,seen,Option.map_some],row,BranchCalls.shape pc req t p small hit bp⟩

def live (o : Origin) (s : Trajectory.Flat.State) (w : Nat) : Option (List Effects.Event) := do
  let req ← Body.request o w
  let u ← lookup o req
  eval o (inflate s.regs) s.pc u

/-- The two instruction traces also agree before retirement, even for
over-wide register files. In that case RET uses the low 64 bits on both
sides. The bound is needed only when comparing with the reference RET. -/
theorem paired {s : Trajectory.Flat.State} {w : Nat}
    (site : (s.pc,w) ∈ HiddenRegisters.sites) (branch : SailControl.isBranch w = true) :
    live .sail s w = live .generated s w := by
  obtain ⟨req,t,p,asked,act,hit,_⟩ := BranchCalls.sites site branch
  obtain ⟨u,a,hu,_⟩ := bound act hit .sail
  obtain ⟨v,b,hv,_⟩ := bound act hit .generated
  simp only [live,asked,bind,Option.bind_some,a,b]
  by_cases ret : p = .ret
  · subst p
    have unique (z : Program) (hz : plan s.pc z = some .ret) : z = .ret 30 64 0 := by
      unfold plan at hz
      split at hz <;> cases hz
      rfl
    rw [unique u hu,unique v hv]
    rfl
  · have fit : p = .ret → (inflate s.regs) 30 < 2^64 := fun h => False.elim (ret h)
    have equal : BranchCalls.taken .sail (inflate s.regs) p =
        BranchCalls.taken .generated (inflate s.regs) p := by
      cases p <;> simp [BranchCalls.taken,Condition.flagsEq]
    rw [sound _ hu fit,sound _ hv fit,asSource,asSource,equal]

private def allowed : Program → Bool
  | .flags _ d => d / 2 == 0 || d / 2 == 1 || d / 2 == 4
  | _ => true

/-- The common result is always a nonempty trace, even before assuming
a successful reference execution or a representable return address. -/
theorem total {s : Trajectory.Flat.State} {w : Nat}
    (site : (s.pc,w) ∈ HiddenRegisters.sites) (branch : SailControl.isBranch w = true) :
    ∃ es, es ≠ [] ∧ live .sail s w = some es ∧ live .generated s w = some es := by
  obtain ⟨req,t,p,asked,act,hit,_⟩ := BranchCalls.sites site branch
  obtain ⟨u,a,_,_⟩ := bound act hit .sail
  have all (tag : Nat) (small : tag ≤ 5) :
      (rows tag).all (fun x => allowed (select .sail x.2)) = true := by
    have h : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have ok : allowed u = true := by
    obtain ⟨x,matchKey,rfl⟩ := Option.map_eq_some_iff.mp a
    exact List.all_eq_true.mp (all req.1 (BranchCalls.raw _ _ _ act).1)
      x (List.mem_of_find?_eq_some matchKey)
  rw [← paired site branch]
  simp only [live,asked,bind,Option.bind_some,a,and_self]
  cases u with
  | flags x d =>
    simp only [allowed,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with (h|h)|h <;>
      simp only [eval,Condition.flagsEq,SailControl.holds,h,bind,Option.bind_some,Option.pure_def,
        Option.map_some] <;> exact ⟨_,by simp [choose],rfl⟩
  | _ => exact ⟨_,by simp [choose],rfl⟩

/-- Both the writes and the branch-helper request now use a single list
of evaluated events. RET needs the architectural bound on the destination
because the reference effect uses the original untruncated register. -/
theorem binding {s : Trajectory.Flat.State} {w : Nat} {e : Effect}
    (site : (s.pc,w) ∈ HiddenRegisters.sites) (branch : SailControl.isBranch w = true)
    (done : RetailDecode.execute (inflate s.regs) s.bytes s.pc w = some e)
    (fits : e.next < 2^64) :
    ∃ q, BranchHelper.Normal q ∧ BranchHelper.next s.pc q = e.next ∧
      ∀ o, ∃ es, live o s w = some es ∧ BranchCalls.retire s.pc es = some e ∧
        BranchHelper.request es.getLast? = some q ∧ BranchHelper.select o s w = some q := by
  obtain ⟨req,p,t,q,asked,act,hit,events,norm,pc,_⟩ := BranchHelper.covered site branch _ _ done fits
  refine ⟨q,norm,pc,?_⟩
  intro o
  obtain ⟨u,seen,ok,shape⟩ := bound act hit o
  subst t
  obtain ⟨invoked,ordered⟩ := events o
  have fit : p = .ret → (inflate s.regs) 30 < 2^64 := by
    intro ret
    subst p
    rw [BranchCalls.recovered _ _ _ .ret True.intro] at invoked
    change some ⟨(inflate s.regs) 30,[],none⟩ = some e at invoked
    cases invoked
    exact fits
  obtain ⟨yes,bit,out⟩ := Option.bind_eq_some_iff.mp invoked
  refine ⟨_,?_,out,?_,?_⟩
  · simp only [live,asked,seen,bind,Option.bind_some,sound o ok fit,prior,bit,Option.map_some]
  · simpa only [BranchHelper.ordered,bit,bind,Option.bind_some] using ordered
  · simp only [BranchHelper.select,branch,if_true,asked,act,hit,bind,Option.bind_some,ordered]

#print axioms tables
#print axioms bound
#print axioms paired
#print axioms total
#print axioms binding
end NiuePay.BranchOperands
