import HostStaticFlow

/-! A control invariant for checked local and host instructions. Each
    continuation specifies the states at its next instruction and its
    exits. The loop invariant is computed by the ordinary static join. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable (p : Schema.Program) (f : Func) (allows : Nat → Bool)

def Flows (code : Block) (st : St) (D : Dest) : Prop := ∃ o, block p f allows code st = some o ∧ Fine p f o D

/-- `inv` is an invariant at the top of the loop. -/
def Again (l : Loop) (D : Dest) (inv : St) : Prop :=
  ∃ z, round p f (block p f allows l.head) l.cond (block p f allows l.body) inv = some z ∧
    (∀ e ∈ z.back, Sub p f e inv) ∧ (∀ e ∈ z.leave, Meets p f e D.next) ∧
    ∀ x ∈ z.outs, Meets p f x.2.2 (D.exit x.1 x.2.1)

def reenter (l : Loop) (D : Dest) (e : St) : Prop := Meets p f e (Again p f allows l D)

def within (l : Loop) (D : Dest) : Dest where
  next := reenter p f allows l D
  exit leave d := match d with
    | 0 => if leave then D.next else reenter p f allows l D
    | d+1 => D.exit leave d

def dest : Spine Window → Dest
  | [] => ⟨fun _ => False,fun _ _ _ => False⟩
  | .block c::k => ⟨fun st => Flows p f allows (machine.rest c) st (dest k),(dest k).exit⟩
  | .loop l .head _::k =>
    { next := fun a => ∃ u, Static.operand p f a l.cond = some (.Bool,u) ∧ Meets p f u (dest k).next ∧
        Flows p f allows l.body u (within p f allows l (dest k))
      exit := fun leave d => match d with
        | 0 => fun _ => False
        | d+1 => (dest k).exit leave d }
  | .loop l _ _::k => within p f allows l (dest k)

variable {p f allows} {st u a e : St} {D : Dest} {P : St → Prop} {k : Spine Window} {l : Loop}

theorem unwound {leave : Bool} {d : Nat} (ok : (dest p f allows k).exit leave d e) :
    ∃ out, Raw.unwind leave d k = .ok out ∧ Meets p f e (dest p f allows out).next := by
  induction k generalizing d with
  | nil => exact ok.elim
  | cons x k ih =>
    cases x with
    | block c => simpa [Raw.unwind] using ih ok
    | loop l q first =>
      cases d with
      | succ d => cases q <;> simpa [Raw.unwind] using ih ok
      | zero =>
        cases q
        case head => exact ok.elim
        all_goals
          cases leave
          · exact ⟨.loop l .top false::k,rfl,.self ok⟩
          · exact ⟨k,rfl,.self ok⟩

/-- The head of a loop runs from its invariant. -/
theorem looped (ok : Again p f allows l (dest p f allows k) e) {first : Bool} :
    Flows p f allows l.head e (dest p f allows (.loop l .head first::k)) := by
  have whole := ok
  obtain ⟨z,pass,back,leave,outs⟩ := ok
  simp only [round,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at pass
  obtain ⟨h,head,_,deep,pass⟩ := pass
  refine ⟨h,head,?_⟩
  have exits : ∀ x ∈ h.exits, (∀ b d e, (b,d,e) ∈ outer h.exits → Meets p f e ((dest p f allows k).exit b d)) →
      Meets p f x.2.2 ((dest p f allows (.loop l .head first::k)).exit x.1 x.2.1) := by
    rintro ⟨b,d,e⟩ inside out
    cases d with
    | zero => simpa using List.all_eq_true.mp deep _ inside
    | succ d => exact out b d e (List.mem_filterMap.mpr ⟨_,inside,rfl⟩)
  split at pass
  · rename_i a next
    simp only [Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,Prod.exists] at pass
    obtain ⟨t,u,cond,_,rfl,b,body,rfl⟩ := pass
    refine ⟨?_,fun x inside => exits x inside fun b d e o => outs (b,d,e) (List.mem_append.mpr (.inl o))⟩
    intro e eq
    rw [next] at eq; cases eq
    refine .self ⟨u,cond,leave u (by simp),b,body,?_,?_⟩
    · intro e eq
      exact .self ⟨_,back e (by simp [eq]),whole⟩
    · rintro ⟨b',d,e⟩ inside
      cases d with
      | succ d => exact outs (b',d,e) (List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨_,inside,rfl⟩)))
      | zero =>
        cases b'
        · exact .self ⟨_,back e (List.mem_append.mpr (.inr (ofHere inside))),whole⟩
        · exact leave e (List.mem_cons_of_mem _ (ofHere inside))
  · rename_i next
    simp only [Option.pure_def,Option.some.injEq] at pass
    subst pass
    exact ⟨fun e eq => (next e eq).elim,
      fun x inside => exits x inside fun b d e o => outs (b,d,e) o⟩

theorem splitBlock {x : Stmt} {xs : Block} (ok : Flows p f allows (x::xs) st D) :
    ∃ a, stmt p f allows x st = some a ∧ Fine p f a ⟨fun e => Flows p f allows xs e D,D.exit⟩ := by
  obtain ⟨o,ok,next,exits⟩ := ok
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,one,ok⟩ := ok
  refine ⟨a,one,?_⟩
  split at ok
  · rename_i eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact ⟨fun e h => by rw [eq] at h; contradiction,exits⟩
  · rename_i u eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨b,rest,rfl⟩ := ok
    refine ⟨fun e h => ?_,fun x inside => exits x (List.mem_append.mpr (.inl inside))⟩
    rw [eq] at h; cases h
    exact .self ⟨b,rest,next,fun x inside => exits x (List.mem_append.mpr (.inr inside))⟩

#print axioms unwound
#print axioms looped
#print axioms splitBlock
end Makoto.S1.HostLive.StaticFlow
