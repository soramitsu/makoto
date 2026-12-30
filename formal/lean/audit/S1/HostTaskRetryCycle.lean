import RawRun

/-! Recognize a block path ending in a continue to its own loop.
    The accumulated charge counts executed statements. Empty
    windows pop without spending a tick. Dynamic advice stays an
    explicit input, as in the raw control semantics. -/
namespace Makoto.S1.Raw.Retry
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Budget} {c : Config Window} {l : Loop}
    {xs : List Window} {k : Spine Window} {t cost : Nat} {ds : List Advice}


def scan (p : Program) : List Advice → List Window → Option Nat
  | [],_ => none
  | _,[] => none
  | a::rest,w::ws =>
    match machine.fetch w with
    | none => scan p rest ws
    | some (stmt,next) =>
      if a.moreTasks then none else
      match plan p a stmt with
      | .next => (scan p rest (next::ws)).map Nat.succ
      | .enter code => (scan p rest (machine.start code::next::ws)).map Nat.succ
      | .jump 0 false => if rest.isEmpty then some 1 else none
      | _ => none

def atStack (c : Config Window) (k : Spine Window) (t : Nat) : Config Window :=
  ⟨⟨c.live.fid,k,false,c.live.unlock⟩,c.saved,t⟩

def top (c : Config Window) (l : Loop) (k : Spine Window) (t : Nat) :=
  atStack c (.loop l .top false :: k) t

def inside (c : Config Window) (l : Loop) (k : Spine Window) (t : Nat) (xs : List Window) :=
  atStack c (xs.map Cont.block ++ .loop l .body false :: k) t

theorem back (l : Loop) (k : Spine Window) (ws : List Window) :
    unwind false 0 (ws.map Cont.block ++ .loop l .body false :: k) =
      .ok (.loop l .top false :: k) := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem scanRun (ok : scan p ds xs = some cost) (paid : t + cost ≤ b.steps)
    (c : Config Window) (l : Loop) (k : Spine Window) :
    run machine p b (inside c l k t xs) ds = (.running,top c l k (t+cost)) := by
  induction ds generalizing xs cost t with
  | nil => cases ok
  | cons a rest ih =>
    cases xs with
    | nil => cases ok
    | cons w ws =>
      rw [scan] at ok
      rw [run]
      cases found : machine.fetch w with
      | none =>
        rw [found] at ok
        simp only [inside,atStack,List.map_cons,List.cons_append,step,dispatch,found,
          fetch,moving,Config.set,continuing,ite_true]
        exact ih ok paid
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [found] at ok
        cases hold : a.moreTasks <;> simp only [hold,Bool.false_eq_true,ite_false,ite_true] at ok
        case true => contradiction
        have room : t+1 ≤ b.steps := by
          cases op : plan p a stmt <;> rw [op] at ok <;> try contradiction
          case next => obtain ⟨n,_,rfl⟩ := Option.map_eq_some_iff.mp ok; omega
          case enter => obtain ⟨n,_,rfl⟩ := Option.map_eq_some_iff.mp ok; omega
          case jump d leave =>
            cases d <;> cases leave <;> try contradiction
            cases rest <;> simp at ok
            omega
        simp only [inside,atStack,List.map_cons,List.cons_append,step,dispatch,found,
          fetch,hold,Bool.and_false,Bool.false_eq_true,ite_false,Nat.not_lt.mpr room]
        cases act : plan p a stmt <;> rw [act] at ok <;> try contradiction
        case next =>
          obtain ⟨n,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
          have go := ih tail (t := t+1) (by omega)
          rw [show t + 1 + n = t + n.succ by omega] at go
          exact go
        case enter code =>
          obtain ⟨n,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
          have go := ih tail (t := t+1) (by omega)
          rw [show t + 1 + n = t + n.succ by omega] at go
          exact go
        case jump d leave =>
          cases d <;> cases leave <;> try contradiction
          cases rest <;> simp at ok
          subst cost
          simp only [Raw.act,unwind,back,moving,Config.set,continuing,ite_true,run]
          rfl

#print axioms back
#print axioms scanRun
end Makoto.S1.Raw.Retry
