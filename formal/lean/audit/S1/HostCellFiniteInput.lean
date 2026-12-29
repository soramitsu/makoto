import HostCellFiniteCurrent

/-! Keep the port and descriptor replies from the original input. Only
    the second environment response changes, to one byte of ASCII "1"
    in the eight-byte output window. No parent locals are supplied. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

def count : Host.Reply := ⟨1,[49,0,0,0,0,0,0,0]⟩

def replace (r : Host.Reply) : HostLive.Machine.Tape emptyObs := fun i site =>
  if i = 1 then
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else inputsAt 1 i site

theorem supplied (site : HostLive.Site)
    (ok : Host.Admitted emptyObs site.call site.initial count) :
    (replace count 1 site).val = count ∧
      ∀ i, i ≠ 1 → replace count i site = inputsAt 1 i site :=
  ⟨by simp [replace,ok],fun _ ne => by simp [replace,ne]⟩

def input (b : Raw.Budget) (n : Nat) (o : Heap.Oracle) (r := count) :=
  HostReserve.VC.actual {root with budget := b,fuel := n} o (replace r)

def walk (p : Schema.Program) (f : Func) (b : Raw.Budget) :
    Nat → Cursor → Memory → Option Start
  | 0,c,s => some ⟨c,s,prior⟩
  | n+1,c,s => do
    guard (independent p c.live.stack && !spent Raw.machine b c)
    let .ok d := effectAt Raw.machine (generic grant) p f s c.live.stack | none
    let e := Raw.step Raw.machine p b d.advice c
    guard ((generic grant).shape p f d.data && decide (e.status = .running) && d.result.isNone)
    walk p f b n e.state d.data

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat} {c : Cursor}
    {s : Memory} {q : Start} {k : Raw.Spine Raw.Window}

theorem unchanged (ok : independent p k = true) (o : Heap.Oracle) :
    effectAt Raw.machine (generic o) p f s k =
      effectAt Raw.machine (generic grant) p f s k := by
  cases k with
  | nil => rfl
  | cons a tail =>
    cases a with
    | loop l ph first => cases ph <;> rfl
    | block w =>
      simp only [independent,effectAt] at ok ⊢
      cases eq : Raw.machine.fetch w with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,rest⟩ := pair
        rw [eq] at ok
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
        simp only [generic,HostReserve.engine,HostReserve.perform,ok.1,Bool.false_eq_true,
          ite_false,HostBox.perform,ok.2]

theorem walked (ok : walk p f b n c s = some q) (o : Heap.Oracle) :
    q.aux = prior ∧ Live Raw.machine (generic o) p f b n c s q.ctrl q.data ∧
    ∀ extra why i ticks,
      drive Raw.machine (generic o) p f b extra q.ctrl q.data = .rejected why i ticks →
      drive Raw.machine (generic o) p f b (extra+n) c s = .rejected why i ticks := by
  induction n generalizing c s with
  | zero => rw [walk] at ok; cases ok; exact ⟨rfl,.here _ _,fun _ _ _ _ h => h⟩
  | succ n ih =>
    rw [walk] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
      Bool.not_eq_true'] at ok
    obtain ⟨_,⟨plain,room⟩,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i d did
    simp only [Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq,
      Option.isNone_iff_eq_none] at ok
    obtain ⟨_,⟨⟨shape,go⟩,value⟩,later⟩ := ok
    have same := unchanged (s := s) (f := f) plain o
    have shaped : (generic o).shape p f d.data = true := shape
    obtain ⟨blank,path,resume⟩ := ih later
    refine ⟨blank,.more ⟨same.trans did,shaped,go,value⟩ path,?_⟩
    intro extra why i ticks last
    rw [Nat.add_succ,drive]
    simp only [room,Bool.false_eq_true,ite_false,same,did,shaped,ite_true,go,value,
      resume extra why i ticks last]
    rfl

def small (p : Schema.Program) (f : Func) (c : Cursor) (t : Store) : Bool :=
  let m := HostBox.start (input root.budget 64 grant) f t
  (walk p f root.budget 64 c m).any fun q =>
    Raw.Full.place Raw.machine q.ctrl.live.stack == 16 && q.ctrl.ticks == 53 &&
    q.ctrl.live.fid == 17 && q.data.host.world.history == [.env,.env]

theorem exhausted {t : Store} (fn : p.fns[10]? = some f)
    (init : Raw.beginAt Raw.machine p 10 = some c) (prep : Calls.prepare p f [] = some t)
    (ok : small p f c t = true) (o : Heap.Oracle) :
    HostReserve.enter p (input root.budget 64 o) = .rejected .limit 16 53 ∧
    ∃ q : Start, Live Raw.machine (generic o) p f root.budget 64 c
      (HostBox.start (input root.budget 64 o) f t) q.ctrl q.data ∧
      q.ctrl.live.fid = 17 ∧ q.data.host.world.history = [.env,.env] := by
  simp only [small,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨q,path,⟨⟨⟨atSite,tick⟩,fid⟩,history⟩⟩ := ok
  obtain ⟨_,live,replay⟩ := walked path o
  refine ⟨?_,q,live,fid,history⟩
  have done := replay 0 .limit 16 53 (by rw [drive,atSite,tick]; rfl)
  simp only [HostReserve.enter,input,HostReserve.VC.actual,root,
    show ¬ (3:Nat) = 0 by decide,ite_false,fn,init,prep]
  exact done

#print axioms supplied
#print axioms unchanged
#print axioms walked
#print axioms exhausted
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
