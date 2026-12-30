import WindowsServiceObserved
import HostCellEntryOwners

/-! At every ordinary cut the allocation cursor accounts for exactly the
    identities granted so far. A fault marker can only be the recognized
    constructor at this same cut, with its untouched state. -/
namespace Makoto.S1.WindowsSource.EchoLaunch
open Schema Raw.Full HostLive HostLive.StaticFlow.CellStep.Constructor
open HostLive.StaticFlow.CellStep Entry
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c z : Raw.Config Raw.Window} {s v : HostBox.Memory obs} {bs : List UInt8} {t : Store}
    {why : Raw.Full.Fault} {out : Dispatch.Result obs}

def OnlyLimit (out : Dispatch.Result obs) :=
  ∀ e site ticks, out = .ordinary (.rejected e site ticks) → e = .limit

def Front (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (c : Raw.Config Raw.Window) (t : Store) (out : Dispatch.Result obs) :=
  ∀ k z v, Live Raw.machine (Entry.engine obs a.oracle) p f a.budget k c
      (HostBox.start a f t) z v →
    valid (Entry.engine obs a.oracle) p f (HostBox.start a f t) v ∧
    Inventory a f t v ∧ k + Raw.rank a.budget z ≤ Raw.rank a.budget c ∧
    z.ticks ≤ a.budget.steps ∧
    (∀ d, effectAt Raw.machine (Entry.engine obs a.oracle) p f v z.live.stack = .ok d →
      Proposed (Entry.engine obs a.oracle) (HostBox.start a f t) d) ∧
    (k < a.fuel → 0 < v.stock.length ∧
      ∀ e, Fails Raw.machine (Entry.engine obs a.oracle) p f a.budget z v e →
        e = .limit ∨ (e = .invalid ∧ out = .handoff ⟨z,v,fun _ => none⟩))

theorem inventory (ready : Boot p a f c t)
    (path : Live Raw.machine (Entry.engine obs a.oracle) p f a.budget k c
      (HostBox.start a f t) z v) :
    valid (Entry.engine obs a.oracle) p f (HostBox.start a f t) v ∧ Inventory a f t v ∧
    k + Raw.rank a.budget z ≤ Raw.rank a.budget c ∧
    (∀ d, effectAt Raw.machine (Entry.engine obs a.oracle) p f v z.live.stack = .ok d →
      Proposed (Entry.engine obs a.oracle) (HostBox.start a f t) d) := by
  obtain ⟨_,slot,_,args⟩ := ready
  have init := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) args
  have unique : ((Entry.engine obs a.oracle).books (HostBox.start a f t)).Nodup :=
    HostBox.fresh (by rw [init.1]; exact init.2) a.oracle a.next a.fuel
  have shape : (Entry.engine obs a.oracle).shape p f (HostBox.start a f t) = true := by
    change Calls.engine.shape p f (Calls.boot f a.fid t a.budget a.input) = true
    rw [Calls.bootShape slot]
    exact (Calls.prepared args).2.2.2.2.2
  obtain ⟨ok,bound,proposed⟩ := preserved (HostReserve.lawful obs a.oracle) path shape unique
  refine ⟨ok,?_,bound,proposed⟩
  obtain ⟨_,perm,nd,_⟩ := ok
  obtain ⟨le,ids,stock,count⟩ := prefixFlow path
  change (HostBox.start a f t).stock = ids ++ v.stock at stock
  rw [HostReserve.books,HostReserve.books,stock,← List.append_assoc] at perm
  rw [HostReserve.books] at nd
  refine ⟨le,nd,ids,stock,count,?_⟩
  rw [← init.1]
  exact (List.perm_append_right_iff v.stock).mp perm

theorem evaluated (decoded : Raw.decodeAll bs = some p) (ready : Boot p a f c t) :
    Dispatch.read bs a = Dispatch.eval p f a.budget a.oracle a.fuel c (HostBox.start a f t) := by
  simp only [Dispatch.read,EchoLock.decodeExact,decoded,Dispatch.start,Nat.ne_of_gt ready.1,
    ite_false,ready.2.1,ready.2.2.1,ready.2.2.2]

theorem guarded (decoded : Raw.decodeAll bs = some p) (ready : Boot p a f c t)
    (ok : OnlyLimit (Dispatch.read bs a)) : Front p a f c t (Dispatch.read bs a) := by
  intro k z v path
  obtain ⟨valid,book,bound,proposed⟩ := inventory ready path
  have early := cost path (by rw [Transcript.startTick ready]; exact Nat.zero_le _)
  refine ⟨valid,book,bound,early,proposed,?_⟩
  intro room
  refine ⟨HostReserve.remaining path room,?_⟩
  intro e bad
  have seen := observed path room bad
  rw [← evaluated decoded ready] at seen
  cases hit : Dispatch.read bs a with
  | ordinary outcome =>
    rw [hit] at seen
    cases outcome with
    | success => exact False.elim seen
    | rejected why i ticks => exact .inl (seen.1.trans (ok why i ticks hit))
  | handoff w =>
    rw [hit] at seen
    exact .inr ⟨seen.1,congrArg _ seen.2⟩

#print axioms inventory
#print axioms evaluated
#print axioms guarded
end Makoto.S1.WindowsSource.EchoLaunch
