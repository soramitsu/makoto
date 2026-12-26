import SemanticsCondition
import SemanticsBodyDuty
import SemanticsDecodeRoute
import InnerEntry

/-! The three complete AArch32 SEVL decoders, from their LLVM entry through
the condition test, the assertion and the instruction body to their return.
For every instruction word, register state, heap, link address and stack
placement they do what the pinned Sail path decides. -/
namespace NiuePay.SemanticsDecoder
open SemanticsPending SemanticsMachine SemanticsImage SemanticsBodies SemanticsCondition
set_option autoImplicit false
set_option maxRecDepth 65536

abbrev A1 := "zdecode_aarch32_instrs_SEVL_A1enc_A_txt"
abbrev T1 := "zdecode_aarch32_instrs_SEVL_T1enc_A_txt"
abbrev T2 := "zdecode_aarch32_instrs_SEVL_T2enc_A_txt"

section
variable {σ P : Type} (m : Memory σ P) (callee : Callee σ)

def conclude (f : Func) (n : Nat) (t : Term) (r : Env P × σ) : Res (Word × σ) :=
  match t with
  | .jump l => walk m callee f n l r.1 r.2
  | .branch c x y => do
    let v ← integer m r.1 c
    walk m callee f n (if v = 0 then y else x) r.1 r.2
  | .ret t x => do
    let v ← integer m r.1 x
    .ok (t.norm v,r.2)
  | .abort => .error .aborted

theorem straight_append (xs ys : List Instr) (e : Env P) (s : σ) :
    straight m callee (xs ++ ys) e s = straight m callee xs e s >>= fun r => straight m callee ys r.1 r.2 := by
  induction xs generalizing e s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,straight]
    cases one m callee e s x with
    | error => rfl
    | ok r => exact ih r.1 r.2

/-- Run a block up to a call and continue from the result of that call. -/
theorem through {f : Func} {n l : Nat} {b : Block} {before rest : List Instr} {dst : Nat} {ty : Ty}
    {name : String} {args : List (Ty × Operand)} {xs : List Word} {e e0 : Env P} {s s0 : σ}
    (found : f.blocks.find? (fun b => b.label == l) = some b)
    (split : b.code = before ++ .call dst ty name args :: rest)
    (pre : straight m callee before e s = .ok (e0,s0)) (given : arguments m e0 args = .ok xs) :
    walk m callee f (n+1) l e s = callee name xs s0 >>= fun r =>
      straight m callee rest (e0.set dst (.int (ty.norm r.1))) r.2 >>= conclude m callee f n b.exit := by
  simp only [walk,found,need]
  change (straight m callee b.code e s >>= _) = _
  rw [split,straight_append,pre]
  change (straight m callee (_ :: rest) e0 s0 >>= _) = _
  simp only [straight,one,given]
  change ((callee name xs s0 >>= _) >>= _ >>= _) = _
  cases callee name xs s0 with
  | error => rfl
  | ok r =>
    change (straight m callee rest (e0.set dst (.int (ty.norm r.1))) r.2 >>= _) =
      (straight m callee rest (e0.set dst (.int (ty.norm r.1))) r.2 >>= _)
    congr 1
end

abbrev Below := invoke (cells 80)

section
variable (text : Nat → Word) (el el0 pan event x : Word) (g : List Cell)

def envA1 : Env Loc := (((((((bind [x]).set 2 (.ptr (.slot 0))).set 3 (.ptr (.slot 1))).set 4 (.ptr (.slot 2))).set 5
  (.ptr (.slot 3))).set 6 (.ptr (.slot 4))).set 7 (.ptr (.slot 5))).set 8 (.ptr (.slot 6))
def slotsA1 : List (Option Cell) := [some ⟨.i32,none⟩,some ⟨.i64,some x⟩,some ⟨.i32,none⟩,some ⟨.i8,none⟩,
  some ⟨.i32,none⟩,some ⟨.i8,none⟩,some ⟨.i32,none⟩]
def envT : Env Loc := (((((bind [x]).set 2 (.ptr (.slot 0))).set 3 (.ptr (.slot 1))).set 4 (.ptr (.slot 2))).set 5
  (.ptr (.slot 3))).set 6 (.ptr (.slot 4))
def slotsT : List (Option Cell) := [some ⟨.i32,none⟩,some ⟨.i32,some (Ty.i32.norm x)⟩,some ⟨.i32,none⟩,
  some ⟨.i8,none⟩,some ⟨.i32,none⟩]

def firstCode (f : Func) : List Instr := (f.blocks.head?.map (·.code)).getD []
def firstExit (f : Func) : Term := (f.blocks.head?.map (·.exit)).getD .abort

/-- What the decoder does after its condition test. -/
def rest (f : Func) (skip dst : Nat) (e : Env Loc) (r : Word × Cells) : Res (Word × Cells) :=
  straight (cells 80) (Below (program text) 40 4) ((firstCode f).drop skip) (e.set dst (.int (Ty.i1.norm r.1))) r.2 >>=
    conclude (cells 80) (Below (program text) 40 4) f 39 (firstExit f)

def closed (r : Res (Word × Cells)) : Res (Word × Cells) := r >>= fun r => .ok (r.1,(cells 80).release 0 r.2)

theorem open_a1 : invoke (cells 80) (program text) 40 5 A1 [x] ⟨g,[]⟩ =
    closed (Below (program text) 40 4 Passed [0] ⟨g,slotsA1 x⟩ >>= rest text (f5 text) 9 9 (envA1 x)) := by
  have outer : invoke (cells 80) (program text) 40 5 A1 [x] ⟨g,[]⟩ =
      closed (walk (cells 80) (Below (program text) 40 4) (f5 text) 40 1 (bind [x]) ⟨g,[]⟩) := by kernel_refl
  exact outer.trans (congrArg closed (through (cells 80) (Below (program text) 40 4)
    (b := ⟨1,firstCode (f5 text),firstExit (f5 text)⟩) (before := (firstCode (f5 text)).take 8)
    (rest := (firstCode (f5 text)).drop 9) (args := [(.i32,.lit 0)])
    (by kernel_refl) (by kernel_refl) (by kernel_refl) (by kernel_refl)))

theorem open_t1 : invoke (cells 80) (program text) 40 5 T1 [x] ⟨g,[]⟩ =
    closed (Below (program text) 40 4 Passed [0] ⟨g,slotsT x⟩ >>= rest text f6 7 7 (envT x)) := by
  have outer : invoke (cells 80) (program text) 40 5 T1 [x] ⟨g,[]⟩ =
      closed (walk (cells 80) (Below (program text) 40 4) f6 40 1 (bind [x]) ⟨g,[]⟩) := by kernel_refl
  exact outer.trans (congrArg closed (through (cells 80) (Below (program text) 40 4)
    (b := ⟨1,firstCode f6,firstExit f6⟩) (before := (firstCode f6).take 6)
    (rest := (firstCode f6).drop 7) (args := [(.i32,.lit 0)])
    (by kernel_refl) (by kernel_refl) (by kernel_refl) (by kernel_refl)))

theorem open_t2 : invoke (cells 80) (program text) 40 5 T2 [x] ⟨g,[]⟩ =
    closed (Below (program text) 40 4 Passed [0] ⟨g,slotsT x⟩ >>= rest text f7 7 7 (envT x)) := by
  have outer : invoke (cells 80) (program text) 40 5 T2 [x] ⟨g,[]⟩ =
      closed (walk (cells 80) (Below (program text) 40 4) f7 40 1 (bind [x]) ⟨g,[]⟩) := by kernel_refl
  exact outer.trans (congrArg closed (through (cells 80) (Below (program text) 40 4)
    (b := ⟨1,firstCode f7,firstExit f7⟩) (before := (firstCode f7).take 6)
    (rest := (firstCode f7).drop 7) (args := [(.i32,.lit 0)])
    (by kernel_refl) (by kernel_refl) (by kernel_refl) (by kernel_refl)))
end

section
variable (text : Nat → Word) (c z v n el el0 pan event cond x : Word)

def ended (event : Word) (k : Nat) : Res (Word × Cells) := .ok (after c z v n el el0 pan event cond k)

theorem skip_a1 : [55,56].map (fun k => closed (rest text (f5 text) 9 9 (envA1 x)
      (0,grown (globals c z v n el el0 pan event cond) (slotsA1 x) k))) =
    [55,56].map (fun k => ended c z v n el el0 pan cond event (7+k)) := by kernel_refl

theorem skip_t1 : [55,56].map (fun k => closed (rest text f6 7 7 (envT x)
      (0,grown (globals c z v n el el0 pan event cond) (slotsT x) k))) =
    [55,56].map (fun k => ended c z v n el el0 pan cond event (5+k)) := by kernel_refl

theorem skip_t2 : [55,56].map (fun k => closed (rest text f7 7 7 (envT x)
      (0,grown (globals c z v n el el0 pan event cond) (slotsT x) k))) =
    [55,56].map (fun k => ended c z v n el el0 pan cond event (5+k)) := by kernel_refl

theorem call_a1 : [55,56].map (fun k => (List.range 16).map fun x => closed (rest text (f5 text) 9 9
      (envA1 (BitVec.ofNat 64 x)) (1,grown (globals c z v n el el0 pan event cond) (slotsA1 (BitVec.ofNat 64 x)) k))) =
    [55,56].map (fun k => (List.range 16).map fun x =>
      if x = 15 then .error .aborted else ended c z v n el el0 pan cond 1 (16+k)) := by kernel_refl

theorem call_t1 : [55,56].map (fun k => closed (rest text f6 7 7 (envT x)
      (1,grown (globals c z v n el el0 pan event cond) (slotsT x) k))) =
    [55,56].map (fun k => ended c z v n el el0 pan cond 1 (12+k)) := by kernel_refl

theorem call_t2 : [55,56].map (fun k => closed (rest text f7 7 7 (envT x)
      (1,grown (globals c z v n el el0 pan event cond) (slotsT x) k))) =
    [55,56].map (fun k => ended c z v n el el0 pan cond 1 (12+k)) := by kernel_refl
end

/-! ### The compiled decoders on typed cells, for every register state -/

def nzcv (s : Regs) : Nat := s.n.toNat*8 + s.z.toNat*4 + s.c.toNat*2 + s.v.toNat
def index (s : Regs) : Nat := nzcv s + 16*s.cond.toNat

theorem nzcv_lt (s : Regs) : nzcv s < 16 := by
  have := s.n.isLt; have := s.z.isLt; have := s.c.isLt; have := s.v.isLt
  unfold nzcv; omega

/-- The register state as the inputs of the Sail condition test. -/
def flags (s : Regs) : EntryCondition.State := ⟨⟨nzcv s,nzcv_lt s⟩,⟨s.cond.toNat,s.cond.isLt⟩⟩

theorem index_lt (s : Regs) : index s < 256 := by
  have := nzcv_lt s; have := s.cond.isLt
  unfold index; omega

theorem index_model (s : Regs) :
    Condition.model (index s % 16) (index s / 16) = EntryCondition.holds (flags s) := by
  have := nzcv_lt s
  have one : index s % 16 = nzcv s := by unfold index; omega
  have two : index s / 16 = s.cond.toNat := by unfold index; omega
  rw [one,two]; rfl

def cellsOf (s : Regs) : Cells := globals (wide s.c) (wide s.z) (wide s.v) (wide s.n) (wide s.el)
  (wide Sail.EL0) (wide s.pan) (wide s.event) (wide s.cond)

theorem packed (s : Regs) : state (wide s.el) (wide Sail.EL0) (wide s.pan) (wide s.event) (index s) = cellsOf s := by
  have bits : ∀ (n z c v : BitVec 1) (k : BitVec 4),
      let i := n.toNat*8 + z.toNat*4 + c.toNat*2 + v.toNat + 16*k.toNat
      flag i 1 = wide c ∧ flag i 2 = wide z ∧ flag i 0 = wide v ∧ flag i 3 = wide n ∧
        BitVec.ofNat 64 (i / 16) = wide k := by decide
  obtain ⟨h1,h2,h0,h3,h4⟩ := bits s.n s.z s.c s.v s.cond
  unfold state cellsOf index nzcv
  rw [h1,h2,h0,h3,h4]

theorem pick {β : Type} {f g : Nat → β} {n : Nat} (h : (List.range n).map f = (List.range n).map g)
    {i : Nat} (lt : i < n) : f i = g i :=
  List.map_inj_left.mp h i (List.mem_range.mpr lt)

theorem either {β : Type} {f g : Nat → β} (h : [55,56].map f = [55,56].map g) (i : Nat) :
    f (55 + odd i) = g (55 + odd i) := by
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
  unfold odd
  split
  · exact h.2
  · exact h.1

section
variable (text : Nat → Word) (s : Regs)

theorem tested {old : List (Option Cell)}
    (h : (List.range 256).map (fun i => invoke (cells 80) (program text) 40 4 Passed [0]
        ⟨(state (wide s.el) (wide Sail.EL0) (wide s.pan) (wide s.event) i).glob,old⟩) =
      (List.range 256).map (held (wide s.el) (wide Sail.EL0) (wide s.pan) (wide s.event) old)) :
    Below (program text) 40 4 Passed [0] ⟨(cellsOf s).glob,old⟩ =
      .ok (bit (EntryCondition.holds (flags s)),grown (cellsOf s) old (55 + odd (index s))) := by
  have h := pick h (index_lt s)
  simp only [held,packed,index_model] at h
  exact h

omit text s in
theorem fifteen : ∀ x : BitVec 4, x.toNat = 15 ↔ x = 15 := by decide

theorem cells_a1 (x : BitVec 4) : ∃ k,
    invoke (cells 80) (program text) 40 5 A1 [wide x] (cellsOf s) =
      if EntryCondition.holds (flags s) then
        if x = 15 then .error .aborted else ended (wide s.c) (wide s.z) (wide s.v) (wide s.n) (wide s.el)
          (wide Sail.EL0) (wide s.pan) (wide s.cond) 1 k
      else ended (wide s.c) (wide s.z) (wide s.v) (wide s.n) (wide s.el)
          (wide Sail.EL0) (wide s.pan) (wide s.cond) (wide s.event) k := by
  have start := open_a1 text (wide x) (cellsOf s).glob
  rw [slotsA1,tested text s (passed_seven text _ _ _ _ _ _ _ _ _ _ _)] at start
  cases hit : EntryCondition.holds (flags s) with
  | false =>
    rw [hit] at start
    refine ⟨7 + (55 + odd (index s)),start.trans ?_⟩
    exact either (skip_a1 text _ _ _ _ _ _ _ _ _ (wide x)) (index s)
  | true =>
    rw [hit] at start
    refine ⟨16 + (55 + odd (index s)),start.trans ?_⟩
    have run := pick (either (call_a1 text (wide s.c) (wide s.z) (wide s.v) (wide s.n) (wide s.el)
      (wide Sail.EL0) (wide s.pan) (wide s.event) (wide s.cond)) (index s)) x.isLt
    have eq : BitVec.ofNat 64 x.toNat = wide x := by
      apply BitVec.eq_of_toNat_eq
      simp [wide]
    simp only [eq] at run
    refine Eq.trans run ?_
    simp only [fifteen x,if_true]

theorem cells_t1 (x : Word) : ∃ k,
    invoke (cells 80) (program text) 40 5 T1 [x] (cellsOf s) =
      ended (wide s.c) (wide s.z) (wide s.v) (wide s.n) (wide s.el) (wide Sail.EL0) (wide s.pan) (wide s.cond)
        (if EntryCondition.holds (flags s) then 1 else wide s.event) k := by
  have start := open_t1 text x (cellsOf s).glob
  rw [slotsT,tested text s (passed_five text _ _ _ _ _ _ _ _ _)] at start
  cases hit : EntryCondition.holds (flags s) with
  | false =>
    rw [hit] at start
    exact ⟨5 + (55 + odd (index s)),start.trans (either (skip_t1 text _ _ _ _ _ _ _ _ _ x) (index s))⟩
  | true =>
    rw [hit] at start
    exact ⟨12 + (55 + odd (index s)),start.trans (either (call_t1 text _ _ _ _ _ _ _ _ _ x) (index s))⟩

theorem cells_t2 (x : Word) : ∃ k,
    invoke (cells 80) (program text) 40 5 T2 [x] (cellsOf s) =
      ended (wide s.c) (wide s.z) (wide s.v) (wide s.n) (wide s.el) (wide Sail.EL0) (wide s.pan) (wide s.cond)
        (if EntryCondition.holds (flags s) then 1 else wide s.event) k := by
  have start := open_t2 text x (cellsOf s).glob
  rw [slotsT,tested text s (passed_five text _ _ _ _ _ _ _ _ _)] at start
  cases hit : EntryCondition.holds (flags s) with
  | false =>
    rw [hit] at start
    exact ⟨5 + (55 + odd (index s)),start.trans (either (skip_t2 text _ _ _ _ _ _ _ _ _ x) (index s))⟩
  | true =>
    rw [hit] at start
    exact ⟨12 + (55 + odd (index s)),start.trans (either (call_t2 text _ _ _ _ _ _ _ _ _ x) (index s))⟩
end

/-! ### What Sail decides -/

theorem names : (InnerChain.decoder 2137).name = A1 ∧ (InnerChain.decoder 2138).name = T1 ∧
    (InnerChain.decoder 2139).name = T2 ∧
    ∀ j ∈ [(2137 : Fin 3909),2138,2139], (InnerChain.decoder j).target = Sevl := by decide +kernel

open InnerRequests InnerHandlers InnerPaths InnerChain InnerRealized InnerJoin OperandMachine
set_option maxHeartbeats 4000000

variable {α : Type}

/-- The condition field of an A32 opcode, the operand of the A1 decoder. -/
def condField (w : BitVec 32) : BitVec 4 := w.extractLsb' 28 4

/-- What pinned Sail decides for the three decoders, for every instruction
word, condition flags and prior state. -/
def verdict (first : Bool) (a : Environment α) : Decision :=
  if EntryCondition.holds a.regs.flags then
    if first && condField a.regs.word == 15 then .exception (.failed "src/instrs32.sail:43243.29-43243.30")
    else .out (.call 0)
  else .out .quiet

theorem rows : bodyAt 2137 = ⟨[⟨e212,.require e215 "src/instrs32.sail:43243.29-43243.30"⟩],[]⟩ ∧
    bodyAt 2138 = ⟨[],[]⟩ ∧ bodyAt 2139 = ⟨[],[]⟩ := by
  refine ⟨?_,?_,?_⟩ <;> rfl

theorem single : ∀ j ∈ [(2137 : Fin 3909),2138,2139], ∃ o, (decoder j).family = .single o true := by
  intro j mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨_,rfl⟩

theorem selected (a : Environment α) (j : Fin 3909) (mem : j ∈ [(2137 : Fin 3909),2138,2139]) (c : Bool) :
    (select (decoder j) a.regs (lengths a) c).2 =
      if EntryCondition.holds a.regs.flags then .call 0 else .quiet := by
  obtain ⟨o,h⟩ := single j mem
  simp only [select,h]
  cases EntryCondition.holds a.regs.flags <;> rfl

theorem sail_t (a : Environment α) (j : Fin 3909) (mem : j ∈ [(2138 : Fin 3909),2139])
    (s : Store (World α)) : InnerEntry.run a j s false = (s,verdict false a) := by
  have body : bodyAt j = ⟨[],[]⟩ := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rows.2.1
    · exact rows.2.2
  unfold InnerEntry.run enter
  rw [body,selected a j (List.mem_cons_of_mem _ mem)]
  unfold verdict
  cases EntryCondition.holds a.regs.flags <;> rfl

theorem fifteen_field (w : BitVec 32) :
    (((ExecutionOperands.slice ⟨28,4,by decide,by decide⟩ w.toNat).toNat : Int) = 15) ↔ condField w = 15 := by
  have eq : ExecutionOperands.slice ⟨28,4,by decide,by decide⟩ w.toNat = condField w := by
    apply BitVec.eq_of_toNat_eq
    simp [ExecutionOperands.slice,condField,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  rw [eq,← fifteen]
  omega

theorem sail_a1 (a : Environment α) (s : Store (World α)) :
    InnerEntry.run a 2137 s false = (s,verdict true a) := by
  unfold InnerEntry.run enter
  rw [rows.1,selected a 2137 (by simp)]
  have word : (inputs a.regs (lengths a)).word = a.regs.word.toNat := rfl
  have passed : (inputs a.regs (lengths a)).passed = EntryCondition.holds a.regs.flags := rfl
  have key := fifteen_field a.regs.word
  unfold verdict
  by_cases high : condField a.regs.word = 15#4 <;> cases hit : EntryCondition.holds a.regs.flags <;>
    simp [follow,source,sourceAction,holds,InnerPaths.frame,ExecutionWrites.eval,ExecutionWrites.test,
      ExecutionWrites.binary,ExecutionWrites.bit,e212,e215,e213,e214,word,passed,hit,key,high,encode,checkArm]

/-- The operand that the instruction table passes to each decoder. T32
decoders take a unit, whose machine word is unconstrained here. -/
inductive Passes (w : BitVec 32) : Fin 3909 → Word → Prop
  | a1 : Passes w 2137 (wide (condField w))
  | t1 (x) : Passes w 2138 x
  | t2 (x) : Passes w 2139 x

theorem decision (a : Environment α) {j : Fin 3909} {x : Word} (pass : Passes a.regs.word j x)
    (s : Store (World α)) (c : Bool) : InnerEntry.run a j s c = (s,verdict (j == 2137) a) := by
  have side : InnerEntry.run a j s c = InnerEntry.run a j s false := by
    cases c
    · rfl
    · exact InnerEntry.same a j s
  rw [side]
  cases pass with
  | a1 => exact sail_a1 a s
  | t1 => exact sail_t a 2138 (by simp) s
  | t2 => exact sail_t a 2139 (by simp) s

/-! ### The compiled decoders follow that decision -/

/-- A call runs the body and returns its state. A failed condition returns
with every live byte unchanged. A failed assertion stops the process. -/
def Follows (l : Layout) (limit : Nat) (h : Heap) (r : Regs) (d : Decision) (out : Res (Word × Bytes)) : Prop :=
  match d with
  | .out (.call 0) => Outcome l limit (fun v k => v = 0 ∧ Represents l k (Sail.sevl r) ∧ Writes [7] l h k) out
  | .out .quiet => Outcome l limit (fun v k => v = 0 ∧ Represents l k r ∧ Writes [] l h k) out
  | .exception (.failed _) => ∃ e, out = .error e ∧ (e = .aborted ∨ Refused l limit e)
  | _ => False

section
variable {l : Layout} {base : Nat → Nat} (link : Linked l base) {h : Heap} {r : Regs}
  (rep : Represents l h r) (text : Nat → Word)
include link rep

theorem called {k : Nat} (name : String) (x : Word)
    (run : invoke (cells 80) (program text) 40 5 name [x] (cellsOf r) =
      ended (wide r.c) (wide r.z) (wide r.v) (wide r.n) (wide r.el) (wide Sail.EL0) (wide r.pan) (wide r.cond) 1 k) :
    Outcome l 80 (fun v k => v = 0 ∧ Represents l k (Sail.sevl r) ∧ Writes [7] l h k)
      (invoke (bytes l) (program text) 40 5 name [x] ⟨h,[],0⟩) := by
  refine clause link rep text 80 40 5 k name x [7] run ?_
  intro i out
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | 7 => simp at out
  | i+8 => rfl

theorem skipped {k : Nat} (name : String) (x : Word)
    (run : invoke (cells 80) (program text) 40 5 name [x] (cellsOf r) =
      ended (wide r.c) (wide r.z) (wide r.v) (wide r.n) (wide r.el) (wide Sail.EL0) (wide r.pan) (wide r.cond)
        (wide r.event) k) :
    Outcome l 80 (fun v k => v = 0 ∧ Represents l k r ∧ Writes [] l h k)
      (invoke (bytes l) (program text) 40 5 name [x] ⟨h,[],0⟩) :=
  clause link rep text 80 40 5 k name x [] run fun _ _ => rfl

/-- For every instruction word, represented state, heap, layout and message
address, each complete decoder does what pinned Sail decides. -/
theorem follows (a : Environment α) (agrees : a.regs.flags = flags r) {j : Fin 3909} {x : Word}
    (pass : Passes a.regs.word j x) (s : Store (World α)) (c : Bool) :
    (InnerEntry.run a j s c).1 = s ∧ Follows l 80 h r (InnerEntry.run a j s c).2
      (invoke (bytes l) (program text) 40 5 (decoder j).name [x] ⟨h,[],0⟩) := by
  rw [decision a pass]
  refine ⟨rfl,?_⟩
  simp only [verdict,agrees]
  cases pass with
  | a1 =>
    obtain ⟨k,run⟩ := cells_a1 text r (condField a.regs.word)
    rw [names.1]
    cases hit : EntryCondition.holds (flags r) with
    | false =>
      simp only [hit,Bool.false_eq_true,if_false] at run ⊢
      exact skipped link rep text A1 _ run
    | true =>
      by_cases high : condField a.regs.word = 15
      · simp only [hit,if_true,high] at run
        simp only [high,if_true,beq_self_eq_true,Bool.and_self,Follows]
        rw [show cellsOf r = initial l h from (initial_words rep).symm] at run
        exact aborts link rep.mapped text 80 40 5 A1 _ run
      · simp only [hit,if_true,high,if_false] at run
        have no : (condField a.regs.word == 15) = false := beq_eq_false_iff_ne.mpr high
        simp only [no,Bool.and_false,Bool.false_eq_true,if_true,if_false]
        exact called link rep text A1 _ run
  | t1 =>
    obtain ⟨k,run⟩ := cells_t1 text r x
    rw [names.2.1]
    cases hit : EntryCondition.holds (flags r) with
    | false =>
      simp only [hit,Bool.false_eq_true,if_false] at run ⊢
      exact skipped link rep text T1 x run
    | true =>
      simp only [hit,if_true] at run
      exact called link rep text T1 x run
  | t2 =>
    obtain ⟨k,run⟩ := cells_t2 text r x
    rw [names.2.2.1]
    cases hit : EntryCondition.holds (flags r) with
    | false =>
      simp only [hit,Bool.false_eq_true,if_false] at run ⊢
      exact skipped link rep text T2 x run
    | true =>
      simp only [hit,if_true] at run
      exact called link rep text T2 x run
end

open SemanticsBodyDuty SemanticsDecode

/-! ### One decoder call as a phase of the threaded machine -/


/-- `none` is the process stop of a failed Sail assertion. Any other stop
of the compiled code would be `some none`. -/
def phase (l : Layout) (text : Nat → Word) (j : Fin 3909) (x : Word) (h : Heap) : Option (Option Heap) :=
  match invoke (bytes l) (program text) 40 5 (decoder j).name [x] ⟨h,[],0⟩ with
  | .ok (_,s) => some (some s.heap)
  | .error .aborted => none
  | .error _ => some none

/-- With 640 free stack bytes every such call has the result of the Sail
decision, keeps the representation of the whole state and keeps the flag. -/
theorem duty {l : Layout} (p : Representation l α) {base : Nat → Nat} (link : Linked l base) {stack : Nat}
    (room : Roomy l stack 80) (text : Nat → Word) {t : Input α} {h : Heap} (holds : p.Holds t h)
    (a : Environment α) (agrees : a.regs.flags = flags (p.view t)) {j : Fin 3909} {x : Word}
    (pass : Passes a.regs.word j x) (s : Store (World α)) (c : Bool) :
    match (InnerEntry.run a j s c).2 with
    | .out (.call 0) => ∃ post, phase l text j x h = some (some post) ∧
        p.Holds (p.put t (Sail.sevl (p.view t))) post ∧
        SemanticsABI.pending p.flag post = SemanticsABI.pending p.flag h
    | .out .quiet => ∃ post, phase l text j x h = some (some post) ∧ p.Holds (p.put t (p.view t)) post ∧
        SemanticsABI.pending p.flag post = SemanticsABI.pending p.flag h
    | .exception (.failed _) => phase l text j x h = none
    | _ => False := by
  have out := (follows link holds.1 text a agrees pass s c).2
  have keep : ∀ (f : Regs → Regs) (writes : List Nat), (∀ i ∈ writes, i < 9) →
      Outcome l 80 (fun v k => v = 0 ∧ Represents l k (f (p.view t)) ∧ Writes writes l h k)
        (invoke (bytes l) (program text) 40 5 (decoder j).name [x] ⟨h,[],0⟩) →
      ∃ post, phase l text j x h = some (some post) ∧ p.Holds (p.put t (f (p.view t))) post ∧
        SemanticsABI.pending p.flag post = SemanticsABI.pending p.flag h := by
    intro f writes small out
    obtain ⟨v,s,ran,_,rep,quiet⟩ := returns room out
    have same : ∀ a, Outside l a → s.heap a = h a :=
      fun a away => quiet a away.1 fun i mem => away.2 i (small i mem)
    refine ⟨s.heap,by simp only [phase,ran],⟨by rw [p.read]; exact rep,
      p.footprint t _ h _ same holds.2⟩,?_⟩
    simp only [SemanticsABI.pending,SemanticsABI.octet,same p.flag p.apart]
  rw [decision a pass] at out ⊢
  revert out
  simp only [verdict]
  split
  · split
    · rintro ⟨e,ran,stop⟩
      rcases stop with rfl | no
      · simp only [phase,ran]
      · exact absurd ⟨stack,room⟩ no.2
    · exact keep Sail.sevl [7] (by simp)
  · exact keep id [] (by simp)

/-- The premises hold for some heap at every register state and word. -/
theorem instances (r : Regs) (w : BitVec 32) (a : Environment α) :
    ∃ b : Environment α, b.regs.flags = flags r ∧ b.regs.word = w ∧
      Represents sample (sampleHeap r) r ∧ Linked sample sampleBase ∧ Roomy sample 8192 80 :=
  ⟨{a with regs := {a.regs with flags := flags r, word := w}},rfl,rfl,
    sample_state r,sample_linked,sample_roomy 80 (by decide)⟩

#print axioms open_a1
#print axioms call_a1
#print axioms cells_a1
#print axioms cells_t1
#print axioms cells_t2
#print axioms names
#print axioms sail_a1
#print axioms decision
#print axioms follows
#print axioms duty
#print axioms instances
end NiuePay.SemanticsDecoder
