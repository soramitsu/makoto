import ValidatorBridgeJoinRun

/-! Recover the state at entry from the executable initializer. A branch
    exit records the current bounds evidence apart from the length facts
    used by the Rust join. -/
namespace Makoto.S1.ValidatorBridge.Flow.Entry
open Schema Raw Raw.Full
set_option autoImplicit false

variable {p : Schema.Program} {f : Func} {args : List Value} {s : Store}

theorem initial (ok : init p f args = some s) :
    Static.Models p f (Static.begin f) s := by
  have shape := (initialized ok).2.2.1
  simp only [init,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨count,_⟩,_,_,_,_,_,live,_,_,rfl⟩ := ok
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape
  refine ⟨shape.1,fun l v d at' decl => Static.fitsHas (shape.2 l v d at' decl),?_,?_,?_,?_,?_⟩
  · intro l v pi x whole at' found hole
    rcases Static.padded at' with here|⟨far,_⟩
    · have full := List.all_eq_true.mp live v (List.mem_of_getElem? here)
      exact absurd hole (Static.liveGet full found)
    · rw [count] at far
      simp [Static.St.isWhole,Static.begin,List.getElem?_append,Nat.not_lt.mpr far,
        List.getElem?_replicate] at whole
      split at whole <;> cases whole
  · intro l v may at'
    rcases Static.padded at' with here|⟨_,rfl⟩
    · have near : l < f.params.length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp here).choose
      simp [Static.St.may,Static.begin,List.getElem?_append,near] at may
    exact noHole
  all_goals simp [Static.begin]

def measures : Bound → List (Place × Nat)
  | (.Index i,q,none) => [(q,i)]
  | (.Range i j,q,none) => [(q,i),(q,j)]
  | _ => []

def record (st : Static.St) : Flow.Frame :=
  ⟨⟨st.whole,st.maybe,st.holes,st.facts,st.index.flatMap measures⟩,st.index⟩

theorem recorded (st : Static.St) : Static.Sub p f st (record st).view := fun _ m =>
  ⟨m.size,m.typed,m.full,m.none,m.clean,m.fact,
    fun z q n ok => m.index z q n (List.mem_filter.mp ok).1⟩

def merge (a b : Static.Out) : Option Flow.Frame :=
  combine (a.next.map record) (b.next.map record)

theorem projected (a b : Static.Out) :
    (merge a b).map Flow.Frame.state =
      join (a.next.map (Flow.Frame.state ∘ record)) (b.next.map (Flow.Frame.state ∘ record)) := by
  simpa only [Option.map_map] using projects (a.next.map record) (b.next.map record)

def after (p : Schema.Program) (f : Func) (a b : Static.Out) (rest : Block) : Bool :=
  a.exits.isEmpty && b.exits.isEmpty &&
  match merge a b with
  | none => rest.isEmpty
  | some z =>
    match Static.block p f rest z.view with
    | some ⟨none,[]⟩ => true
    | _ => false

variable {a b o : Static.Out} {u : Static.St} {code : Block} {w : Window}

theorem arm (ok : after p f a b (machine.rest w) = true) (side : o = a ∨ o = b)
    (checked : Static.block p f code u = some o) :
    Static.Flows p f (machine.rest (machine.start code)) u (Static.dest p f [.block w]) := by
  simp only [after,Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨left,right⟩,tail⟩ := ok
  rw [machine.init]
  refine ⟨o,checked,fun e eq => ?_,?_⟩
  · have edge : a.next.map record = some (record e) ∨ b.next.map record = some (record e) := by
      rcases side with rfl|rfl
      · exact .inl (by rw [eq]; rfl)
      exact .inr (by rw [eq]; rfl)
    obtain ⟨z,joined,sub⟩ := combined (p := p) (f := f) edge
    change merge a b = some z at joined
    simp only [joined] at tail
    refine ⟨_,(recorded e).trans sub,?_⟩
    change Static.Flows p f (machine.rest w) z.view (Static.dest p f [])
    split at tail
    · rename_i accepted
      exact ⟨_,accepted,by simp [Static.Fine]⟩
    contradiction
  · have none : o.exits = [] := side.elim (fun h => h ▸ left) (fun h => h ▸ right)
    simp [none]

#print axioms initial
#print axioms recorded
#print axioms projected
#print axioms arm
end Makoto.S1.ValidatorBridge.Flow.Entry
