import DataBoxOracleRun
import DataBytes

/-! Checked entry from a decoded canonical Core package. Assign names
    above the initial identities. At most one can be used by each
    instruction of the allocation prefix. -/
namespace Makoto.S1.Raw.Full.BoxOracle
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 3000000

def function (p : Program) (f : Func) : Bool :=
  (f.locals.all fun d => boundSlot p d) && bounded p 64 f.ret &&
    f.body.any fun code => scan p f code (Static.begin f)

def initial (t : Store) (next count : Nat) : State :=
  ⟨t,next,List.range' (t.inventory.foldr Nat.max 0 + 1) count⟩

abbrev Result := Outcome Window State Value Fault

def enter (oracle : Oracle) (next : Nat) (p : Program) (fid : Nat) (args : List Value)
    (b : Budget) (fuel : Nat) : Result :=
  if b.depth = 0 then .rejected .limit 0 0 else
  match p.fns[fid]? with
  | none => .rejected .invalid 0 0
  | some f =>
    match f.body,init p f args with
    | some code,some t =>
      if function p f then
        drive machine (engine oracle) p f b fuel ⟨Raw.start machine fid code,[],0⟩ (initial t next code.length)
      else .rejected .invalid 0 0
    | _,_ => .rejected .invalid 0 0

def entry (oracle : Oracle) (next : Nat) (bytes : List UInt8) (fid : Nat) (args : List Value)
    (b : Budget) (fuel : Nat) : Result :=
  match decodeAll bytes with
  | none => .rejected .invalid 0 0
  | some p => enter oracle next p fid args b fuel

variable {p : Program} {f : Func} {t : Store} {args : List Value} {code : Block}
variable {fid : Nat} {bytes : List UInt8}

theorem upper {a : Nat} {xs : List Nat} (inside : a ∈ xs) : a ≤ xs.foldr Nat.max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp inside with rfl | tail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

theorem fresh (ok : t.inventory.Nodup) (oracle : Oracle) (next count : Nat) :
    ((engine oracle).books (initial t next count)).Nodup := by
  rw [books]
  refine List.nodup_append.mpr ⟨ok,List.nodup_range',fun a present b stock eq => ?_⟩
  change a ∈ t.inventory at present
  have bound := upper present
  obtain ⟨i,_,rfl⟩ := List.mem_range'.mp stock
  omega

theorem models (ok : init p f args = some t) : Models p f (Static.begin f) t := by
  have shape := (initialized ok).2.2.1
  simp only [Full.typed,Bool.and_eq_true,beq_iff_eq,zipAll] at shape
  simp only [init,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨count,_⟩,_,_,_,_,_,live,_,_,rfl⟩ := ok
  constructor
  · exact shape.1
  · exact fun i v d at' decl => fitsHas (shape.2 i v d at' decl)
  · intro l v pi x whole at' found hole
    have near : l < args.length := by
      rw [count]
      simp only [St.isWhole,Static.begin,List.getElem?_append] at whole
      split at whole
      · rename_i first; simpa using first
      · rw [List.getElem?_replicate] at whole; split at whole <;> simp at whole
    rw [List.getElem?_append_left near] at at'
    exact absurd hole (liveGet (List.all_eq_true.mp live v (List.mem_of_getElem? at')) found)
  · intro l v may at'
    rcases padded at' with here | ⟨_,rfl⟩
    · have near : l < f.params.length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp here).choose
      simp [St.may,Static.begin,List.getElem?_append,near] at may
    · exact noHole
  all_goals simp [Static.begin]

/-- The ordinary entry and the allocating entry have the same admissibility
    test. The static checker adds only the prefix and the type bounds. -/
theorem starts (checked : function p f = true) (body : f.body = some code)
    (init' : init p f args = some t) (fid next : Nat) :
    Closed p f ∧ Ready p f ⟨Raw.start machine fid code,[],0⟩ (initial t next code.length) := by
  simp only [function,Bool.and_eq_true,List.all_eq_true,body,Option.any_some] at checked
  exact ⟨⟨fun _ d at' => checked.1.1 d (List.mem_of_getElem? at'),checked.1.2⟩,.inr
    ⟨rfl,machine.start code,Static.begin f,rfl,models init',by rw [machine.init]; exact checked.2,
      by simp [machine.init,initial]⟩⟩

/-- The oracle and its initial cursor are arbitrary. At every budget a
    checked entry either returns with the existing Full correctness
    guarantee, exhausts a limit, or reports a named source fault. -/
theorem fromBytes (read : decodeAll bytes = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (checked : function p f = true) (init' : init p f args = some t)
    (oracle : Oracle) (next : Nat) (b : Budget) (fuel : Nat) :
    match entry oracle next bytes fid args b fuel with
    | .success out => Correct machine (engine oracle) p f b ⟨Raw.start machine fid code,[],0⟩
        (initial t next code.length) out
    | .rejected why _ _ => why = .limit ∨ Named why := by
  simp only [entry,read,enter,index,body,init',checked,if_true]
  by_cases depth : b.depth = 0
  · rw [if_pos depth]; exact .inl rfl
  · rw [if_neg depth]
    obtain ⟨ty,ready⟩ := starts checked body init' fid next
    exact safety ty ready (fresh (initialized init').2.1 oracle next code.length) b fuel

#print axioms fromBytes
end Makoto.S1.Raw.Full.BoxOracle
