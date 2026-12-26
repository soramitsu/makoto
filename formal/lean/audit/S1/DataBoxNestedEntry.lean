import DataBoxNestedStep

/-! A checked allocation site may execute repeatedly. The finite driver
    spends one unit of evaluation fuel on every effect, even on a back
    edge or a non-allocating instruction. Reserve that many fresh names,
    independent of source length. Remove unused names on return. -/
namespace Makoto.S1.Raw.Full.BoxOracle.Nested
open Schema
open Static hiding block Inv function
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Program} {f : Func} {c : Config Window} {s : State} {oracle : Oracle}

/-- A checked run cannot get stuck or report an invalid Core operation.
    On success Full.correct also accounts for all ownership at every cut. -/
theorem safety (closed : Closed p f) (inv : Inv p f c s.store)
    (distinct : ((engine oracle).books s).Nodup) (b : Budget) (fuel : Nat)
    (stock : fuel ≤ s.stock.length) :
    match drive machine (engine oracle) p f b fuel c s with
    | .success out => Correct machine (engine oracle) p f b c s out
    | .rejected why _ _ => why = .limit ∨ Named why := by
  cases eq : drive machine (engine oracle) p f b fuel c s with
  | success out => exact Full.correct (lawful oracle) distinct eq
  | rejected why i ticks =>
    change why = .limit ∨ Named why
    induction fuel generalizing c s with
    | zero => cases eq; exact .inl rfl
    | succ fuel ih =>
      rw [drive] at eq
      cases room : spent machine b c with
      | true => rw [room] at eq; cases eq; exact .inl rfl
      | false =>
        have next := advance closed inv room (by omega) distinct
        simp only [room,Bool.false_eq_true,if_false] at eq
        cases e : effectAt machine (engine oracle) p f s c.live.stack with
        | error err =>
          rw [e] at next eq
          cases eq
          exact .inr next
        | ok d =>
          rw [e] at next eq
          obtain ⟨⟨shape,h⟩,used⟩ := next
          dsimp only at h shape
          have typed' : (engine oracle).shape p f d.data = true := shape
          simp only [typed',if_true] at eq
          rcases h with ⟨go,none,rest⟩ | ⟨done,v,returned,end'⟩
          · have preserved := checkedStep (keeps (lawful oracle) e) distinct typed' none
            rw [go,none] at eq
            cases cut : drive machine (engine oracle) p f b fuel (step machine p b d.advice c).state d.data with
            | success out => rw [cut] at eq; contradiction
            | rejected _ _ _ =>
              rw [cut] at eq; cases eq
              exact ih rest preserved.2.2.1 (by omega) cut
          · have finish' : (engine oracle).finish p f d.data v = true := end'
            simp [done,returned,finish'] at eq

def accepts (p : Program) (f : Func) (code : Block) : Bool :=
  match block p f code (Static.begin f) with
  | some ⟨none,[]⟩ => true
  | _ => false

def function (p : Program) (f : Func) : Bool :=
  (f.locals.all fun d => boundSlot p d) && bounded p 64 f.ret &&
    f.body.any (accepts p f)

def enter (oracle : Oracle) (next : Nat) (p : Program) (fid : Nat) (args : List Value)
    (b : Budget) (fuel : Nat) : Result :=
  if b.depth = 0 then .rejected .limit 0 0 else
  match p.fns[fid]? with
  | none => .rejected .invalid 0 0
  | some f =>
    match f.body,init p f args with
    | some code,some t =>
      if function p f then
        drive machine (engine oracle) p f b fuel ⟨Raw.start machine fid code,[],0⟩ (initial t next fuel)
      else .rejected .invalid 0 0
    | _,_ => .rejected .invalid 0 0

def entry (oracle : Oracle) (next : Nat) (bytes : List UInt8) (fid : Nat) (args : List Value)
    (b : Budget) (fuel : Nat) : Result :=
  match decodeAll bytes with
  | none => .rejected .invalid 0 0
  | some p => enter oracle next p fid args b fuel

variable {p : Program} {f : Func} {t : Store} {args : List Value} {code : Block}
variable {fid : Nat} {bytes : List UInt8}

theorem starts (checked : function p f = true) (body : f.body = some code)
    (init' : init p f args = some t) (fid : Nat) :
    Closed p f ∧ Inv p f ⟨Raw.start machine fid code,[],0⟩ t := by
  simp only [function,Bool.and_eq_true,List.all_eq_true,body,Option.any_some] at checked
  obtain ⟨⟨locals,ret⟩,ok⟩ := checked
  refine ⟨⟨fun _ d at' => locals d (List.mem_of_getElem? at'),ret⟩,rfl,
    Static.begin f,models init',?_⟩
  show Flows p f (machine.rest (machine.start code)) _ _
  rw [machine.init]
  unfold accepts at ok
  split at ok <;> try contradiction
  exact ⟨_,by assumption,by simp,by simp⟩

/-- The oracle and its initial cursor are arbitrary. At every budget a
    checked entry either returns with the existing Full correctness
    guarantee, exhausts a limit, or reports a named source fault. -/
theorem fromBytes (read : decodeAll bytes = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (checked : function p f = true) (init' : init p f args = some t)
    (oracle : Oracle) (next : Nat) (b : Budget) (fuel : Nat) :
    match entry oracle next bytes fid args b fuel with
    | .success out => Correct machine (engine oracle) p f b ⟨Raw.start machine fid code,[],0⟩
        (initial t next fuel) out
    | .rejected why _ _ => why = .limit ∨ Named why := by
  simp only [entry,read,enter,index,body,init',checked,if_true]
  by_cases depth : b.depth = 0
  · rw [if_pos depth]; exact .inl rfl
  · rw [if_neg depth]
    obtain ⟨ty,ready⟩ := starts checked body init' fid
    exact safety (s := initial t next fuel) ty ready (fresh (initialized init').2.1 oracle next fuel)
      b fuel (by simp [initial])

variable {next fuel : Nat} {b : Budget} {out : Answer Window State Value}

/-- Every returned or retired identity comes from the arguments or from
    the consumed prefix of fresh names. Exactly one name is consumed per
    successful draw in the cursor interval. None can appear twice. -/
theorem owners
    (read : decodeAll bytes = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (checked : function p f = true) (init' : init p f args = some t)
    (ran : entry oracle next bytes fid args b fuel = .success out) :
    next ≤ out.memory.next ∧ out.memory.store.ids = [] ∧ out.value.live = true ∧
    fits p false 64 f.ret out.value = true ∧ (out.value.owners ++ out.memory.store.retired).Nodup ∧
    ∃ issued, (initial t next fuel).stock = issued ++ out.memory.stock ∧
      grants oracle out.memory.next = grants oracle next + issued.length ∧
      (out.value.owners ++ out.memory.store.retired).Perm (args.flatMap Value.owners ++ issued) := by
  simp only [entry,read,enter,index,body,init',checked,if_true] at ran
  split at ran <;> try contradiction
  obtain ⟨le,issued,stock,count⟩ := driveFlow ran
  obtain ⟨_,_,_,⟨_,finish',perm,nodup,_⟩,_⟩ :=
    Full.correct (lawful oracle) (fresh (initialized init').2.1 oracle next fuel) ran
  change finish p f out.memory.store out.value = true at finish'
  simp only [Full.finish,Bool.and_eq_true,List.isEmpty_iff] at finish'
  obtain ⟨⟨empty,live⟩,typed⟩ := finish'
  have done : out.memory.store.inventory = out.memory.store.retired := by simp [Store.inventory,empty]
  rw [books,books,done,stock,← List.append_assoc,← List.append_assoc] at perm
  rw [books,done,← List.append_assoc] at nodup
  refine ⟨le,empty,live,typed,(List.nodup_append.mp nodup).1,issued,stock,count,?_⟩
  rw [← (initialized init').1]
  apply List.perm_iff_count.mpr
  intro i
  have exactCount := List.perm_iff_count.mp perm i
  rw [List.count_append,List.count_append (l₁ := (initial t next fuel).store.inventory ++ issued)] at exactCount
  exact Nat.add_right_cancel exactCount


#print axioms safety
#print axioms fromBytes
#print axioms owners
end Makoto.S1.Raw.Full.BoxOracle.Nested
