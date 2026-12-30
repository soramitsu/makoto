import HostProjectedFlowEntry

/-! Only a checked projected call can depend on a grant, and only at
    the current allocation cursor. Arbitrary oracle suffixes stay free. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {k : Spine Window} {x y : Window} {c : Config Window} {first : Bool}

def asks : Spine Window → Bool
  | .block x::_ => (machine.fetch x).any fun pair => extra pair.1.kind
  | _ => false

theorem firstEffect {stmt : Schema.Stmt} (checked : Code p f st (stmt :: code) post)
    (oracle : Heap.Oracle) (m : HostBox.Memory obs) :
    perform oracle p m stmt.kind =
      perform (fun _ => extra stmt.kind && oracle m.next) p m stmt.kind := by
  cases checked with
  | atom pass _ => exact decision pass oracle m
  | stop | fork | loop => rfl

theorem localEffect (route : Route p f st k) (oracle : Heap.Oracle) (m : HostBox.Memory obs) :
    effectAt machine (engine obs oracle) p f m k =
      effectAt machine (engine obs (fun _ => asks k && oracle m.next)) p f m k := by
  cases route with
  | top | head | body => rfl
  | @block w tail _ _ _ sub checked next =>
    cases found : machine.fetch w with
    | none => simp only [effectAt,found]
    | some pair =>
      obtain ⟨stmt,y⟩ := pair
      have current := machine.current w
      rw [found] at current
      cases pos : machine.rest w with
      | nil => rw [pos] at current; contradiction
      | cons item rest =>
        rw [pos] at current checked
        simp only [Option.map_some,uncons,Option.some.injEq,Prod.mk.injEq] at current
        cases current.1
        simp only [effectAt,asks,found,Option.any_some]
        exact firstEffect checked oracle m

#print axioms firstEffect
#print axioms localEffect
end Makoto.S1.HostReserve.Projected.Flow
