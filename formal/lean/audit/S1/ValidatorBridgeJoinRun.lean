import ValidatorBridgeJoin
import DataStaticRun

/-! Check a common final block once, after merging all of its incoming
    validation states. The execution can start on any of the incoming
    edges, with the store from that edge. -/
namespace Makoto.S1.ValidatorBridge.Flow
open Schema Raw Raw.Full
set_option autoImplicit false

def terminal (p : Schema.Program) (f : Func) (xs : List (Option Frame)) (code : Block) : Bool :=
  f.locals.all (Static.boundSlot p) && Static.bounded p 64 f.ret &&
  match xs.foldl combine none with
  | none => false
  | some z =>
    match Static.block p f code z.view with
    | some ⟨none,[]⟩ => true
    | _ => false

variable {xs : List (Option Frame)} {t : Frame} {p : Schema.Program} {f : Func}
variable {s r : Store} {c d : Config Window} {w : Window} {b : Budget} {n : Nat} {why : Fault}

/-- The check supplies both the declaration bounds and the initial
    invariant. A break escaping the final block is not a return. -/
theorem resumed (ok : terminal p f xs (machine.rest w) = true) (edge : some t ∈ xs)
    (model : Static.Models p f t.view s) (alone : c.saved = [])
    (atBlock : c.live.stack = [.block w]) :
    Static.Closed p f ∧ Static.Inv p f c s := by
  simp only [terminal,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨locals,ret⟩,test⟩ := ok
  obtain ⟨z,computed,_,joined⟩ := result edge model
  simp only [computed] at test
  refine ⟨⟨fun _ _ slot => locals _ (List.mem_of_getElem? slot),ret⟩,alone,z.view,joined,?_⟩
  rw [atBlock]
  change Static.Flows p f (machine.rest w) z.view (Static.dest p f [])
  split at test
  · rename_i accepted
    exact ⟨_,accepted,by simp [Static.Fine]⟩
  contradiction

theorem continuation (ok : terminal p f xs (machine.rest w) = true) (edge : some t ∈ xs)
    (model : Static.Models p f t.view s) (alone : c.saved = [])
    (atBlock : c.live.stack = [.block w]) (path : Live machine engine p f b n c s d r) :
    Static.Inv p f d r ∧ (spent machine b d = false →
      Static.Safe (effectAt machine engine p f r d.live.stack) (Static.Ends p f b d)) := by
  obtain ⟨closed,inv⟩ := resumed ok edge model alone atBlock
  have reached := Static.remains closed inv path
  exact ⟨reached,Static.advance closed reached⟩

theorem faults (ok : terminal p f xs (machine.rest w) = true) (edge : some t ∈ xs)
    (model : Static.Models p f t.view s) (alone : c.saved = [])
    (atBlock : c.live.stack = [.block w]) (path : Live machine engine p f b n c s d r)
    (bad : Fails machine engine p f b d r why) :
    (why = .limit ∧ spent machine b d = true) ∨
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] := by
  obtain ⟨closed,inv⟩ := resumed ok edge model alone atBlock
  exact (Static.blames closed (Static.remains closed inv path) bad).imp id Static.named.mp

#print axioms resumed
#print axioms continuation
#print axioms faults
end Makoto.S1.ValidatorBridge.Flow
