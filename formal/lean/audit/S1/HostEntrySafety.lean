import DataCallGuardFlowVerify
import DataCallGuardInput
import HostFlowBytes

/-! Entry safety in the machine named by the caller. The guarded route
    checks the whole program. The host route checks a closed selection.
    Complete coverage is checked against the original decoded body list. -/
namespace Makoto.S1.EntrySafety
open Schema Raw Full Goal Calls.Separation.Local.Pre.StoreView
set_option autoImplicit false
set_option maxHeartbeats 4000000

inductive Choice where
  | guarded
  | host (slots : List Nat)

def bodies (p : Schema.Program) : List Nat :=
  p.fns.zipIdx.filterMap fun (f,i) => if f.body.isSome then some i else none

def entries (p : Schema.Program) : Choice → List Nat
  | .guarded => bodies p
  | .host slots => slots

def covered (p : Schema.Program) (choice : Choice) : Bool :=
  (bodies p).all (entries p choice).contains

def accepts (p : Schema.Program) (depth : Nat) : Choice → Bool
  | .guarded => !(bodies p).isEmpty && (Guard.verify p depth || Guard.Flow.verify p depth)
  | .host slots => decide slots.Nodup && HostLive.StaticFlow.selection p slots

def verify (bs : List UInt8) (depth : Nat) (choice : Choice) (whole : Bool) : Option Schema.Program := do
  let p ← Subset.readCore bs
  guard (accepts p depth choice && (!whole || covered p choice))
  return p

/-- All budgets and input streams on the ordinary machine. -/
def StreamSafe (p : Schema.Program) (i : Nat) (f : Func) : Prop :=
  ∀ args, Static.Admissible p f args → ∀ b n (input : Calls.Oracle),
    (∃ out, Calls.enter p i args b n input = .success out ∧
      Calls.Ensures p i args b n out input ∧ Calls.Lengths p f args out) ∨
    ∃ why site ticks, Calls.enter p i args b n input = .rejected why site ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]

/-- In the host machine use the original arguments, positive depth
    and arbitrary observation, world and tape of ProtectedWith. -/
def Safe (p : Schema.Program) (i : Nat) (f : Func) : Choice → Prop
  | .guarded => StreamSafe p i f
  | .host slots => HostLive.StaticFlow.ProtectedWith slots.contains p i f

def Closed (p : Schema.Program) : Choice → Prop
  | .guarded => Guard.Prepared p
  | .host slots => HostLive.StaticFlow.ClosedCalls p slots.contains

structure Checked (bs : List UInt8) (p : Schema.Program) (choice : Choice) : Prop where
  canonical : ∀ q, Represents bs q ↔ q = p
  nonempty : entries p choice ≠ []
  closed : Closed p choice
  safe : ∀ i ∈ entries p choice, ∃ f, p.fns[i]? = some f ∧ f.body.isSome = true ∧ Safe p i f choice

variable {p : Schema.Program} {i depth : Nat} {choice : Choice}
  {bs : List UInt8} {whole : Bool}

theorem bodySlot : i ∈ bodies p ↔ ∃ g, p.fns[i]? = some g ∧ g.body.isSome = true := by
  simp only [bodies,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨g,j,idx,keep⟩
    split at keep <;> try contradiction
    cases keep
    exact ⟨g,idx,by assumption⟩
  · rintro ⟨g,idx,has⟩
    exact ⟨g,i,idx,by simp [has]⟩

theorem unpack (ok : verify bs depth choice whole = some p) :
    Subset.readCore bs = some p ∧ accepts p depth choice = true ∧
      (whole = true → covered p choice = true) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨_,read,_,⟨accept,full⟩,rfl⟩ := ok
  exact ⟨read,accept,fun must => by simpa [must] using full⟩

theorem guardedReady (ok : Guard.verify p depth || Guard.Flow.verify p depth)
    (read : Subset.readCore bs = some p) : Guard.Prepared p := by
  rcases Bool.or_eq_true_iff.mp ok with single | many
  · have passed : Guard.checkedCore bs depth = some p := by
      simp [Guard.checkedCore,read,single,guard]
    exact (Guard.prepareAll passed).2
  · obtain ⟨accept,matched⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp many).1
    letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
    obtain ⟨_,_,covered,cert⟩ :=
      Guard.Flow.checked (Scan.declared matched) (Guard.Flow.valid many)
    exact ⟨accept,fun _ _ _ _ _ _ _ begins => Guard.Flow.required accept covered cert begins⟩

theorem safeStream {f : Func} {body : Block} (ready : Guard.Prepared p)
    (index : p.fns[i]? = some f) (code : f.body = some body) : StreamSafe p i f := by
  intro args good b n input
  have side := ready.2 i args b f
  rcases Calls.outcome (b := b) (n := n) Mixed.lends ready.1 index code good
      (fun c m => side c m input) with ⟨out,done⟩ | bad
  · obtain ⟨g,c,m,begins,_⟩ := Calls.opened done
    cases Option.some.inj (begins.2.1.symm.trans index)
    exact .inl ⟨out,done,Calls.ensured done,
      Calls.lengths Mixed.lends ready.1 begins (side c m input begins) done⟩
  · exact .inr bad

theorem checked (ok : verify bs depth choice whole = some p) : Checked bs p choice := by
  obtain ⟨read,accept,_⟩ := unpack ok
  cases choice with
  | guarded =>
    simp only [accepts,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at accept
    have ready := guardedReady accept.2 read
    rw [Subset.readExact] at read
    have canon := uniqueAt read
    refine ⟨canon,accept.1,ready,?_⟩
    intro j member
    obtain ⟨g,index,has⟩ := bodySlot.mp member
    obtain ⟨code,body⟩ := Option.isSome_iff_exists.mp has
    exact ⟨g,index,has,safeStream ready index body⟩
  | host slots =>
    have selected := (Bool.and_eq_true_iff.mp accept).2
    rw [Subset.readExact] at read
    obtain ⟨canon,safe⟩ := HostLive.StaticFlow.fromSelection read selected
    have nonempty : slots ≠ [] := by
      rintro rfl
      simp [HostLive.StaticFlow.selection] at selected
    exact ⟨canon,nonempty,HostLive.StaticFlow.closedCalls selected,safe⟩

theorem complete (ok : verify bs depth choice true = some p) :
    Checked bs p choice ∧ ∀ j g, p.fns[j]? = some g → g.body.isSome = true → Safe p j g choice := by
  have all := (unpack ok).2.2 rfl
  have valid := checked ok
  refine ⟨valid,?_⟩
  intro j g idx body
  have mem : j ∈ bodies p := bodySlot.mpr ⟨g,idx,body⟩
  obtain ⟨h,index,_,safe⟩ := valid.safe j (List.contains_iff_mem.mp (List.all_eq_true.mp all j mem))
  cases Option.some.inj (index.symm.trans idx)
  exact safe

#print axioms bodySlot
#print axioms unpack
#print axioms guardedReady
#print axioms safeStream
#print axioms checked
#print axioms complete
end Makoto.S1.EntrySafety
