import EchoParentRound

/-! Open a real nullary call, run the matching checked standalone
    entry, and apply its value to the saved caller. The standalone
    execution supplies the next host world and remaining tape. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

def nullary (p : Schema.Program) (i : Nat) :=
  p.fns[i]?.any fun g => g.intrinsic.isNone && Calls.signature g && g.params.isEmpty

def child (m : Calls.State) (s : Store) (g : Func) (i dst : Nat) : Calls.State :=
  ⟨⟨i,⟨List.replicate g.locals.length empty,[],[]⟩,[],[],some dst⟩,
    m.input,{m.live with store := s} :: m.saved,m.room-1⟩

theorem openChild (who : Caller p f m) (room : 0 < m.room)
    (ok : nullary p i = true) (found : p.fns[i]? = some g) (j : Nat) :
    Machine.perform p (action m s w rs) (.Call (some j) (.Fn i) [] []) =
      .ok {data := ⟨child m s g i j,w,rs⟩} := by
  simp only [nullary,found,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none,
    List.isEmpty_iff] at ok
  obtain ⟨⟨ordinary,sig⟩,params⟩ := ok
  have body : g.body.isSome = true := (Bool.and_eq_true_iff.mp sig).1
  have noHeap : Calls.opOf g = none := by
    cases h : g.body <;> simp [Calls.opOf,ordinary,h]
  have noOut : Calls.output g (some j) [] [] = none := by simp [Calls.output,body]
  have noRead : Calls.readTarget g (some j) [] [] = false := by simp [Calls.readTarget,body]
  simp [Machine.perform,Machine.marked,found,ordinary,Machine.ordinary,Machine.put,Calls.perform,
    who.active,who.fn,who.views,Calls.reach,noHeap,noOut,noRead,Calls.call,sig,params,Calls.lend,
    Calls.steady,room,must,require,bind,Except.bind,pure,Except.pure,child]

def Invocation (p : Schema.Program) (m : Calls.State) (s : Store) (i j : Nat)
    (w : Effects.World) (rs : Machine.Tape obs) (u : Effects.World) (next : Machine.Tape obs)
    (v : Full.Value) (post : Machine.VC.Contract) : Prop :=
  ∃ g b n c t out,
    p.fns[i]? = some g ∧
    Machine.perform p (action m s w rs) (.Call (some j) (.Fn i) [] []) =
      .ok {data := ⟨child m s g i j,w,rs⟩} ∧
    Raw.beginAt machine p i = some c ∧ Calls.prepare p g [] = some t ∧
    drive machine (Machine.engine obs) p g b n c ⟨Calls.boot g i t b m.input,w,rs⟩ = .success out ∧
    Full.Correct machine (Machine.engine obs) p g b c ⟨Calls.boot g i t b m.input,w,rs⟩ out ∧
    post p g out.state out.memory.calls out.memory.world out.value ∧
    u = out.memory.world ∧ next = out.memory.tape ∧ v = out.value ∧
    Calls.resume {m.live with store := s} (some j) [] out.value = some (put s j v)

theorem invoke {b : Budget} {n : Nat} {post : Machine.VC.Contract} {Q : Full.Value → Prop}
    (who : Caller p f m) (room : 0 < m.room) (ok : nullary p i = true)
    (h : Clean s) (slot : j ≤ 30)
    (sat : Machine.VC.satisfies p i [] m.input obs w b n false post)
    (extract : ∀ g c state u v, post p g c state u v → Q v ∧ v.live = true)
    (rs : Machine.Tape obs) : ∃ u next v, Invocation p m s i j w rs u next v post ∧ Q v := by
  obtain ⟨_,g,c,t,fn,start,prep,all⟩ := sat
  specialize all rs
  dsimp only at all
  split at all
  · cases all.2
  · rename_i out result
    obtain ⟨trace,done⟩ := all
    obtain ⟨holds,live⟩ := extract _ _ _ _ _ done
    refine ⟨_,_,out.value,⟨g,b,n,c,t,out,fn,openChild who room ok fn _,start,prep,result,trace,done,
      rfl,rfl,rfl,?_⟩,holds⟩
    simp [Calls.resume,Calls.restore,Calls.result,who.views,guard,h.set slot live]

variable {base : Meaning} {ret : IntTy} {cap : Nat}

theorem read (who : Caller p f m) (room : 0 < m.room) (ok : nullary p i = true)
    (h : Clean s) (slot : j ≤ 30) (total : PortRows.Total p i ret)
    (eqs : Follows p base) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ u next z,
      Invocation p m s i j w rs u next (number z ret)
        (@PortRows.result (HostQuestions.Fixed.extend p obs base) ret) ∧ Data.inRange ret z = true := by
  obtain ⟨steps,run⟩ := total base eqs obs
  have sat := run m.input w ⟨steps,2⟩ (Nat.le_refl 2) (Nat.le_refl _) _ (Nat.le_refl _)
  have valid : ∀ g c state u v, @PortRows.result (HostQuestions.Fixed.extend p obs base) ret
      p g c state u v → IntegerEntry.integer ret v ∧ v.live = true := by
    intro g c state u v post
    refine ⟨post.2,?_⟩
    obtain ⟨z,rfl,_⟩ := post.2
    exact numberLive ..
  obtain ⟨u,next,_,called,z,rfl,bound⟩ := invoke who room ok h slot sat valid rs
  exact ⟨u,next,z,called,bound⟩

def afterPort (s : Store) (port : Int) :=
  put (put s 0 (number port .U16)) 1 (number port .U16)
def configured (s : Store) (port : Int) (cap : Nat) :=
  put (put (afterPort s port) 2 (number cap .U64)) 3 (number cap .U64)

def Readers (p : Schema.Program) (m : Calls.State) (s : Store) (base : Meaning)
    (w : Effects.World) (rs : Machine.Tape obs) (u : Effects.World) (next : Machine.Tape obs)
    (port : Int) (cap : Nat) : Prop :=
  letI := HostQuestions.Fixed.extend p obs base
  ∃ mid tape,
    Invocation p m s 8 0 w rs mid tape (number port .U16) (PortRows.result .U16) ∧
    Machine.perform p (action m (put s 0 (number port .U16)) mid tape) (.Let 1 (.Use (.Copy 0))) =
      .ok {data := action m (afterPort s port) mid tape} ∧
    Invocation p m (afterPort s port) 9 2 mid tape u next (number cap .U64) (PortRows.result .U64) ∧
    Machine.perform p (action m (put (afterPort s port) 2 (number cap .U64)) u next)
        (.Let 3 (.Use (.Copy 2))) = .ok {data := action m (configured s port cap) u next}

structure Configured (s : Store) (port : Int) (cap : Nat) : Prop extends Clean s where
  portWord : s.locals[1]? = some (number port .U16)
  limit : s.locals[3]? = some (number cap .U64)
  valid : Data.inRange .U16 port = true
  bound : cap ≤ EchoCounter.ceiling
  listen : available s 4 = true
  accept : available s 26 = true

theorem configure (who : Caller p f m) (room : 0 < m.room)
    (listen : nullary p 8 = true) (limit : nullary p 9 = true)
    (ports : PortRows.Total p 8 .U16) (caps : PortRows.Total p 9 .U64)
    (eqs : Follows p base) (h : Clean s) (open4 : available s 4 = true)
    (open26 : available s 26 = true) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ u next port cap, Readers p m s base w rs u next port cap ∧
      Configured (configured s port cap) port cap := by
  obtain ⟨mid,tape,port,left,valid⟩ := read who room listen h (by decide : 0 ≤ 30) ports eqs w rs
  have h0 := h.write 0 (EchoReceive.numberFree port .U16)
  have h1 : Clean (afterPort s port) := h0.write 1 (EchoReceive.numberFree ..)
  obtain ⟨u,next,x,right,bound⟩ := read who room limit h1 (by decide : 2 ≤ 30) caps eqs mid tape
  have fit := (Full.rangeEq ..).mp bound
  change 0 ≤ x ∧ x < 2^64 at fit
  let cap := x.toNat
  have value : (cap : Int) = x := Int.toNat_of_nonneg fit.1
  rw [← value] at right
  have h2 := h1.write 2 (EchoReceive.numberFree cap .U64)
  have h3 : Clean (configured s port cap) := h2.write 3 (EchoReceive.numberFree ..)
  have l0 := h.atSlot (by decide : 0 ≤ 30) (number port .U16)
  have l2 := h1.atSlot (by decide : 2 ≤ 30) (number cap .U64)
  have l1 : (afterPort s port).locals[1]? = some (number port .U16) := h0.atSlot (by decide) _
  refine ⟨u,next,port,cap,⟨mid,tape,left,useStep who h0 (by decide) l0 (numberLive ..),
    right,useStep who h2 (by decide) l2 (numberLive ..)⟩,h3,
    (putOther (by decide : 3 ≠ 1)).trans ((putOther (by decide : 2 ≠ 1)).trans l1),
    h2.atSlot (by decide) _,valid,by unfold EchoCounter.ceiling; omega,?_,?_⟩
  · simpa [available,configured,afterPort,put] using open4
  · simpa [available,configured,afterPort,put] using open26

#print axioms configure
end Makoto.S1.HostLive.StaticFlow.EchoParent
