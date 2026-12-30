import HostHeapEarlyLoop

/-! Pending jumps keep an executable one-step proof until the enclosing
    loop supplies their target. Neither an outer jump nor an early
    return is treated as a normal continuation of the current block. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
open Early (Fits Exits Back)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev ExitsTo := List (Bool × Nat × Static.St)
abbrev Scan := Static.St → Block → Option Static.Out

variable {obs : Obs}

def Jump (j : Job obs) (out : ExitsTo) (base : Spine Window) : Post obs :=
  fun z k s => ∃ leave depth st, (leave,depth,st) ∈ out ∧ Ready j st s ∧
    ∀ target, Raw.unwind leave depth base = .ok target → z < j.b.steps →
      j.path 1 z k s (z+1) target s

def Result (j : Job obs) (a : Static.Out) (base : Spine Window) (P : Post obs) : Post obs :=
  fun z k s => Jump j a.exits base z k s ∨ P z k s

def Runs (n : Nat) (j : Job obs) (st : Static.St) (xs : Block) (a : Static.Out) :=
  ∀ {s tick x k rest d}, d ≤ n → Ready j st s → machine.rest x = xs ++ rest →
    j.saved.length + 1 + d ≤ j.b.depth → Room j tick s d →
    Early.Reach j d tick (.block x::k) s (Result j a k (Exits j a.next k rest))

def Sound (n : Nat) (j : Job obs) (visit : Scan) :=
  ∀ {st code a}, visit st code = some a → Runs n j st code a

variable {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}
    {o q : ExitsTo} {next : Option Static.St}

theorem Jump.sub (h : Jump j o k tick m s) (le : ∀ e ∈ o, e ∈ q) :
    Jump j q k tick m s := by
  obtain ⟨b,d,st,mem,ready,step⟩ := h
  exact ⟨b,d,st,le _ mem,ready,step⟩

theorem Jump.skip (h : Jump j o (.block x::k) tick m s) :
    Jump j o k tick m s := by
  obtain ⟨b,d,st,mem,ready,step⟩ := h
  exact ⟨b,d,st,mem,ready,fun target eq => step target (by rw [Raw.unwind];exact eq)⟩

theorem lift (old : Early.Runs n j st xs next) : Runs n j st xs ⟨next,[]⟩ := by
  intro s tick x k rest d le ready pos depth room
  refine Early.Reach.bind (old le ready pos depth room) ?_
  intro i z h r _ space ok
  exact Early.Reach.here space (.inr ok)

theorem closed (run : Runs n j st xs ⟨next,[]⟩) : Early.Runs n j st xs next := by
  intro s tick x k rest d le ready pos depth room
  refine Early.Reach.bind (run le ready pos depth room) ?_
  intro i z h r _ space post
  rcases post with ⟨_,_,_,impossible,_⟩|ok
  · contradiction
  exact Early.Reach.here space ok

theorem thenDo (left : Runs n j st xs a) (next : a.next = some u) (right : Runs n j u ys b) :
    Runs n j st (xs ++ ys) ⟨b.next,a.exits ++ b.exits⟩ := by
  intro s tick x k rest d le ready pos depth room
  rw [List.append_assoc] at pos
  refine Early.Reach.bind (left le ready pos depth room) ?_
  intro i z h r lt enough post
  rcases post with jump|⟨y,rfl,after,_,eq,live⟩
  · exact Early.Reach.here enough (.inl (jump.sub fun _ mem => List.mem_append.mpr (.inl mem)))
  cases Option.some.inj (next.symm.trans eq)
  refine Early.Reach.bind (right (by omega) live after (by omega) enough) ?_
  intro p at' h t _ space more
  rcases more with jump|ok
  · exact Early.Reach.here space (.inl (jump.sub fun _ mem => List.mem_append.mpr (.inr mem)))
  exact Early.Reach.here space (.inr ok)

theorem close (run : Runs n j st xs a) (le : d ≤ n) (ready : Ready j st s)
    (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (room : Room j tick s d) (k : Spine Window) :
    Early.Reach j d tick (.block (machine.start xs)::k) s (Result j a k (Back j a.next k)) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Early.Reach.bind (run le ready start depth room) ?_
  intro i z h r _ space post
  rcases post with jump|⟨y,rfl,done,v,eq,live⟩
  · exact Early.Reach.here space (.inl jump)
  refine Early.Reach.done (Lap.pop (k := k) done live) rfl ?_ (.inr ⟨rfl,v,eq,live⟩)
  simp only [Room] at space ⊢
  constructor <;> omega

#print axioms Jump.skip
#print axioms lift
#print axioms closed
#print axioms thenDo
#print axioms close
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
