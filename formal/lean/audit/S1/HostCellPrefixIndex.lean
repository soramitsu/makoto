import HostCellPrefixSlots

/-! Replay the real bounds ticket, indexed load and LF test. The test
    derives from the admitted slice, independently of unused suffix bytes. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m u : Mem} {xs : List Int}
    {i j k : Nat} {v : Raw.Full.Value} {rv : Schema.Rvalue} {b : Bool} {s : Store}


def mark (m : Mem) (i : Nat) (xs : List Int) : Mem :=
  let a := change m 7 (word i)
  let t := a.calls.live.store
  {a with calls := HostLive.Machine.put a.calls {t with tickets := Raw.Data.Ticket.mk 0 [] 7 xs.length i :: t.tickets}}

def boundOp : StmtKind := .BoundsCheck 7 (.Copy 2) ⟨0,[]⟩
def loadByte : Schema.Rvalue := .Load ⟨0,[.Index 7]⟩
def newline : Schema.Rvalue := .Binary .Eq (.Copy 8) (.Const (.Int "10" .U8))

theorem Slots.marked (ok : Slots p f m) (i : Nat) (xs : List Int) :
    Slots p f (mark m i xs) := by
  have base := ok.set (numberFree i .Usize) 7
  exact ⟨base.who,base.views,base.bound,base.writable,base.room⟩

theorem lookup (i : Nat) (xs : List Int) (n : Nat) :
    slot (mark m i xs) n = slot (change m 7 (word i)) n := rfl

theorem Slots.checked (ok : Slots p f m) (src : slot m 0 = some (EchoParse.input xs))
    (idx : slot m 2 = some (word i)) (within : i < xs.length) :
    HostLive.Machine.perform p m boundOp = .ok {data := mark m i xs} := by
  have row : rowAt m.calls.live.store ⟨0,[]⟩ =
      some ⟨EchoParse.input xs,[],.array,xs.map (fun x => number x .U8),0,xs.length⟩ := by
    unfold slot at src
    simp [rowAt,Raw.Full.cut,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,src,guard,EchoParse.input,
      Raw.Full.Value.kind,Raw.Full.Value.children,Raw.Full.Kind.row]
  have test : decide (0 ≤ (i : Int) ∧ (i : Int) < ((xs.length - 0 : Nat) : Int)) = true := by
    simp [within]
  have safe : ((Calls.touched boundOp).all fun l => !m.calls.live.views.contains l) = true := by
    rw [ok.views]; decide
  unfold boundOp at safe
  have step : Raw.Full.perform f m.calls.live.store boundOp =
      .ok {data := (mark m i xs).calls.live.store} := by
    have ins := ok.assign (by decide : 2 ≤ 7) (by decide) (numberLive i .Usize)
    unfold number at ins
    rw [boundOp,Raw.Full.perform]
    simp only [ok.bound,require,ite_true,bind,Except.bind,must,copy idx (numberLive ..) (EchoReceive.numberFree ..),
      row,number,word,Int.toNat_natCast,test,ins,
      pure,Except.pure]
    simp [word,number,mark,change,HostLive.Machine.put,put,records,Raw.Full.cut]
  unfold boundOp at step
  simp only [boundOp,HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    Calls.perform,ok.who,safe,Calls.inside,step,must,require,bind,Except.bind,pure,Except.pure]
  rfl

theorem Slots.loaded {x : Int} (ok : Slots p f m) (src : slot m 0 = some (EchoParse.input xs))
    (here : xs[i]? = some x) :
    HostLive.Machine.perform p (mark m i xs) (.Let 8 loadByte) =
      .ok {data := change (mark m i xs) 8 (number x .U8)} := by
  have arr : slot (mark m i xs) 0 = some (EchoParse.input xs) := (other (v := word i) (by decide : 7 ≠ 0)).trans src
  have val : slot (mark m i xs) 7 = some (word i) := ok.here (i := 7) (by decide) (by decide) (word i)
  have ticket : Raw.Data.Ticket.mk 0 [] 7 xs.length i ∈ (mark m i xs).calls.live.store.tickets :=
    List.mem_cons_self
  unfold slot at arr val
  have read : Raw.Full.load (mark m i xs).calls.live.store ⟨0,[.Index 7]⟩ = some (number x .U8) := by
    simp [Raw.Full.load,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,arr,Store.nat,val,word,
      EchoParse.input,Raw.Full.Kind.row,guard,ticket,here,number,Raw.Full.Value.live,filled,
      Raw.Full.Value.every]
  refine (ok.marked i xs).write (by decide) (by decide) (by decide) ?_ (numberLive ..)
  simp [loadByte,compute,read,must,require,bind,Except.bind,pure,Except.pure]

theorem Slots.testByte {x : Int} (ok : Slots p f m) (byte : slot m 8 = some (number x .U8))
    (noLF : x ≠ 10) :
    HostLive.Machine.perform p m (.Let 9 newline) = .ok {data := change m 9 (bit false)} := by
  have literal : readOperand m.calls.live.store (.Const (.Int "10" .U8)) =
      some (number 10 .U8,m.calls.live.store) := by cbv
  have eq : Raw.Full.binary .Eq (number x .U8) (number 10 .U8) = .ok (bit false) := by
    simp [Raw.Full.binary,number,Raw.Full.kin,Raw.Full.Value.kind,Raw.Full.Value.owners,
      Raw.Full.Kind.owns,Raw.Full.same,Raw.Full.sameAll,require,bind,Except.bind,pure,Except.pure,noLF]
  refine ok.write (by decide) (by decide) (by decide) ?_ (bitLive ..)
  rw [newline,compute,copy byte (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,literal,eq]
  rfl

#print axioms Slots.checked
#print axioms Slots.loaded
#print axioms Slots.testByte
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
