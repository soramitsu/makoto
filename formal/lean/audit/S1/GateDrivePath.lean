import GateDrivePlain

/-! Realize a typed trace with a single oracle tape and a single finite
    budget. Running cuts preserve the entire remaining driver, allowing
    the next segment to make its own host choices. -/
namespace Makoto.S1.GateRaw.Drive
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f : Func} {obs : Obs} {c d e : Node} {v : Answer}
  {rs xs ys : Replies} {a b z : Machine.Tape obs}

/-- The front of the input tape supplies precisely the consumed replies
    at checked draw calls. The unused list and the remaining tape are
    independent. No condition is placed on answers after a return. -/
inductive Feeds (p : Schema.Program) (f : Func) {obs : Obs} :
    Machine.Tape obs → Replies → Machine.Tape obs → Replies → Prop
  | nil (tape : Machine.Tape obs) (tail : Replies) : Feeds p f tape tail tape tail
  | cons {s : Store} {site : HostLive.Site} {tape rest : Machine.Tape obs}
      {r : Host.Reply} {rs xs : Replies}
      (ready : Machine.check p (frame s) GateLive.kind = some (f,site))
      (reply : (tape 0 site).val = r)
      (more : Feeds p f (Machine.tail tape) rs rest xs) :
      Feeds p f tape (r::rs) rest xs

theorem Feeds.trans (first : Feeds p f a rs b xs) (last : Feeds p f b xs z ys) :
    Feeds p f a rs z ys := by
  induction first with
  | nil => exact last
  | cons ready reply _ ih => exact .cons ready reply (ih last)

theorem Feeds.suffix (h : Feeds p f a rs b xs) :
    ∃ used, rs = used ++ xs ∧ ∀ i, a (i+used.length) = b i := by
  induction h with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | @cons s site tape rest r rs xs ready reply more ih =>
    obtain ⟨used,eq,tail⟩ := ih
    refine ⟨r::used,by rw [eq]; rfl,fun i => ?_⟩
    rw [List.length_cons,← Nat.add_assoc]
    exact tail i

abbrev Events (obs : Obs) := List (Machine.Change obs)
abbrev Result (obs : Obs) := Machine.Result Raw.Block obs

def push (ds : Events obs) (out : Result obs) : Result obs :=
  ds.foldr (fun d r => r.before d) out

def memory (c : Node) (tape : Machine.Tape obs) : Machine.Memory obs := ⟨c.memory,c.world,tape⟩

def run (p : Schema.Program) (f : Func) (c : Node) (tape : Machine.Tape obs)
    (steps fuel : Nat) : Result obs :=
  drive Raw.source (Machine.engine obs) p f ⟨steps,2⟩ fuel c.control (memory c tape)

def continuation (p : Schema.Program) (f : Func) (c : Node) (tape : Machine.Tape obs)
    (steps fuel : Nat) : Answer → Result obs
  | none => run p f c tape steps fuel
  | some x => .success ⟨c.control,memory c tape,x,[],[]⟩

def Finishes (p : Schema.Program) (d : Node) (v : Answer) : Prop :=
  ∀ x, v = some x → Calls.finish p d.memory x = true

def Realized (p : Schema.Program) (f : Func) (obs : Obs) (c d : Node) (v : Answer) : Prop :=
  ∀ tail : Machine.Tape obs, ∃ tape ds bound,
    Feeds p f tape c.stream tail d.stream ∧
    ∀ steps fuel, bound ≤ steps → Finishes p d v →
      run p f c tape steps ((ds : Events obs).length + fuel) =
        push ds (continuation p f d tail steps fuel v)

theorem Realized.trans (start : Realized p f obs c d none) (finish : Realized p f obs d e v) :
    Realized p f obs c e v := by
  intro tail
  obtain ⟨mid,ys,k,suffix,last⟩ := finish tail
  obtain ⟨tape,xs,j,front,first⟩ := start mid
  refine ⟨tape,xs ++ ys,max j k,front.trans suffix,fun steps fuel room ok => ?_⟩
  rw [List.length_append,Nat.add_assoc,first steps _ (Nat.le_trans (Nat.le_max_left _ _) room)
    (fun _ bad => by contradiction),continuation,last steps _ (Nat.le_trans (Nat.le_max_right _ _) room) ok]
  simp [push,List.foldr_append]

private theorem space {cur : Cursor} {n : Nat} (room : cur.ticks < n) :
    spent Raw.source ⟨n,2⟩ cur = false := by
  unfold spent
  split <;> simp [Nat.not_le.mpr room]

theorem edge {adv : Raw.Advice}
    (typed : Calls.shape p d.memory = true) (ctrl : Advances p adv c.control d.control v)
    (lift : ∀ tail : Machine.Tape obs, ∃ tape,
      Feeds p f tape c.stream tail d.stream ∧
      effectAt Raw.source (Machine.engine obs) p f (memory c tape) c.control.live.stack =
        .ok ⟨memory d tail,adv,v⟩) :
    Realized p f obs c d v := by
  intro tail
  obtain ⟨tape,feeds,did⟩ := lift tail
  refine ⟨tape,[⟨memory d tail,adv,v⟩],c.control.ticks+1,feeds,fun steps fuel room ok => ?_⟩
  have act := ctrl steps room
  have stat := congrArg Prod.fst act
  have next := congrArg Prod.snd act
  dsimp only at stat next
  have valid : (Machine.engine obs).shape p f (memory d tail) = true := typed
  change run _ _ _ _ _ (1+fuel) = _
  rw [Nat.add_comm,run,drive]
  simp only [space room,Bool.false_eq_true,ite_false,did,valid,ite_true,stat,next]
  cases v with
  | none => rfl
  | some x =>
    have yes : (Machine.engine obs).finish p f (memory d tail) x = true := ok x rfl
    simp only [status,yes,ite_true]
    rfl

theorem realize (main : p.fns[5]? = some f) (hosts : bodyless p = true)
    (walk : Typed.Walk p f obs c d v) : Realized p f obs c d v := by
  induction walk with
  | idle =>
    intro tail
    refine ⟨tail,[],0,.nil _ _,fun _ _ _ _ => ?_⟩
    rw [List.length_nil,Nat.zero_add]; rfl
  | ordinary effect typed ctrl =>
    apply edge typed ctrl
    intro tail
    exact ⟨tail,.nil _ _,liftOrdinary hosts effect tail⟩
  | host effect typed ctrl =>
    apply edge typed ctrl
    intro tail
    obtain ⟨tape,site,checked,first,rest,did⟩ := liftHost main effect tail
    exact ⟨tape,.cons checked first (by rw [rest]; exact .nil _ _),did⟩
  | thenDo _ _ first last => exact first.trans last

end Makoto.S1.GateRaw.Drive
