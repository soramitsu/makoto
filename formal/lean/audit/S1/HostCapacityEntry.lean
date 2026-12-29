import HostCapacityDrive
import HostGateCover

/-! One depth suffices to establish safety at every budget for the
    two divergent Gate functions. No finite termination bound follows. -/
namespace Makoto.S1.HostLive.StaticFlow.Capacity
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {slots : List Nat} {i depth : Nat} {f : Func}
  {code : Block} {s : Store} {c : Raw.Config Window}

def quiet (p : Schema.Program) :=
  p.fns.all fun g => (Calls.opOf g).isNone && !Calls.byteDecl g

theorem tracks (ok : quiet p = true) : Tracks p := by
  intro f obs w rs stack m m' d same ran
  exact effect ok same ran

theorem liftSafety [Meaning]
    (selected : selection p slots = true) (mem : i ∈ slots)
    (silent : quiet p = true) (fn : p.fns[i]? = some f) (body : f.body = some code)
    (diverges : f.mayDiverge = true) (params : f.params = []) (post : f.ensures = [])
    (start : Raw.beginAt machine p i = some c) (prep : Calls.prepare p f [] = some s)
    (positive : 0 < depth) (scan : Ceiling.scan p 96 (depth-1) code = true)
    (safe : ∀ (obs : Machine.Obs) (w : Effects.World) (tape : Machine.Tape obs) (steps n : Nat),
      SafeEnd (drive machine (Machine.engine obs) p f ⟨steps,depth⟩ n c
        ⟨Calls.boot f i s ⟨steps,depth⟩,w,tape⟩)) :
    GateCover.Result p i := by
  apply GateCover.ofSafety
  · intro g atSlot
    rw [fn] at atSlot
    cases atSlot
    exact diverges
  intro g block atSlot _ args good _ input obs w b room n
  rw [fn] at atSlot
  cases atSlot
  have empty : args = [] := List.length_eq_zero_iff.mp (by rw [good.count,params]; rfl)
  subst args
  obtain ⟨_,idx,accepted⟩ := member selected mem
  rw [fn] at idx
  cases idx
  let old : Raw.Budget := ⟨b.steps,depth⟩
  have cap := Ceiling.initial (b := old) positive fn body scan start
  have begins : ∀ a : Raw.Budget, 0 < a.depth → Calls.Begins p i [] a f c s :=
    fun _ enough => ⟨enough,fn,start,by rw [← Raw.initial machine,start]; rfl,prep⟩
  have ref := entered accepted (begins old positive) Calls.noInput
  have now := entered accepted (begins b room) input
  have distinct := (Calls.bootFirst (fid := i) (b := b) (input := input) prep)
  have unique : (Calls.engine.books (Calls.boot f i s b input)).Nodup := distinct.1.symm ▸ distinct.2
  refine ⟨room,f,c,s,fn,start,prep,?_⟩
  intro tape
  have proof := transport (b := old) (u := b) selected (tracks silent) rfl cap ref now ⟨rfl,rfl⟩
    (safe obs w tape b.steps n)
  dsimp only
  cases ran : drive machine (Machine.engine obs) p f b n c ⟨Calls.boot f i s b input,w,tape⟩ with
  | rejected why a k => rw [ran] at proof; exact ⟨proof,rfl⟩
  | success out =>
    refine ⟨Machine.correct unique ran,?_⟩
    intro clause found
    simp [post] at found

#print axioms tracks
#print axioms liftSafety
end Makoto.S1.HostLive.StaticFlow.Capacity
