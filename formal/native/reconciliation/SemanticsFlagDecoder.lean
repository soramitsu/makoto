import SemanticsFlagBlocks
import SemanticsFlagInstance
import InnerEntry

/-! The complete decoders of CFINV, AXFLAG, XAFLAG and SETPAN, from their LLVM
entry to their return. For every instruction word, register state, heap, stack
and heap placement they do what the pinned Sail path decides, including the
Sail exceptions that they throw. -/
namespace NiuePay.SemanticsFlagDecoder
open SemanticsPending SemanticsFlagMachine SemanticsFlagMemory SemanticsFlagSimulation SemanticsFlagImage
open SemanticsFlagHeap SemanticsFlagRuns SemanticsFlagResult SemanticsFlagBlocks
open SemanticsMachine (Word Val Res Stop Ty apart)
open SemanticsBodies (Regs wide Stored Represents)
set_option autoImplicit false
set_option maxRecDepth 65536

/-! ### What pinned Sail decides -/

open InnerHandlers InnerPaths InnerChain InnerRealized InnerJoin OperandMachine
set_option maxHeartbeats 4000000

variable {α : Type}

theorem named (k : Encoding) : (decoder k.index).name = k.name := by cases k <;> rfl

theorem rows : bodyAt 2949 = ⟨[⟨InnerPaths.e2249,.raise (.error "Undefined" "" "src/instrs64.sail:6786.8-6786.32")⟩],[]⟩ ∧
    bodyAt 2912 = ⟨[⟨InnerPaths.e1716,.raise (.error "Undefined" "" "src/instrs64.sail:2603.8-2603.32")⟩],[]⟩ ∧
    bodyAt 3901 = ⟨[⟨InnerPaths.e1716,.raise (.error "Undefined" "" "src/instrs64.sail:52901.8-52901.32")⟩],[]⟩ ∧
    bodyAt 2135 = ⟨[⟨InnerPaths.e642,.raise (.error "Undefined" "" "src/instrs32.sail:45943.8-45943.32")⟩],[]⟩ ∧
    bodyAt 2136 = ⟨[⟨InnerPaths.e243,.raise (.error "Unpredictable" "" "src/instrs32.sail:45963.8-45963.36")⟩,
      ⟨InnerPaths.e642,.raise (.error "Undefined" "" "src/instrs32.sail:45966.8-45966.32")⟩],[]⟩ := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl

theorem selected (a : Environment α) (k : Encoding) (c : Bool) :
    (select (decoder k.index) a.regs (lengths a) c).2 = .call 0 := by
  have single : ∃ o, (decoder k.index).family = .single o false := by cases k <;> exact ⟨_,rfl⟩
  obtain ⟨o,h⟩ := single
  simp only [select,h]
  rfl

/-- The path model asks its environment whether PSTATE is in an IT block. -/
def reply (a : Environment α) (s : Store (World α)) : Int := a.bank s.state.2 "in_it" []

def verdict (a : Environment α) (s : Store (World α)) (k : Encoding) : Decision :=
  if k = .t1 ∧ reply a s ≠ 0 then
    .exception (.error "Unpredictable" "" "src/instrs32.sail:45963.8-45963.36")
  else if InnerObserve.query a.boot false k.feature then .out (.call 0)
  else .exception (.error "Undefined" "" k.span)

theorem asked (a : Environment α) (j : Fin 3909) (s : Store (World α)) (key : String) (f : FeatureBank.Feature)
    (named : InnerObserve.table.names.lookup key = some f) :
    (InnerEntry.view a j false).read s key [] = ExecutionWrites.bit (InnerObserve.query a.boot false f) := by
  change InnerObserve.observe (base a) InnerObserve.table a.boot false s key [] = _
  unfold InnerObserve.observe
  rw [named]

theorem asked_it (a : Environment α) (j : Fin 3909) (s : Store (World α)) :
    (InnerEntry.view a j false).read s "in_it" [] = a.bank s.state.2 "in_it" [] := by
  change InnerObserve.observe (base a) InnerObserve.table a.boot false s "in_it" [] = _
  unfold InnerObserve.observe
  rw [show InnerObserve.table.names.lookup "in_it" = none by decide,
    show InnerObserve.table.constants.lookup "in_it" = none by decide,
    show InnerObserve.table.fields.lookup "in_it" = none by decide]
  rfl

/-- One question without arguments. -/
abbrev ask (key : String) : ExecutionWrites.Expr :=
  .oracle key 0 InnerPaths.e0 InnerPaths.e0 InnerPaths.e0 InnerPaths.e0 InnerPaths.e0

theorem value {σ : Type} (m : InnerPaths.Machine σ) (s : Store σ) {key : String}
    (plain : key ≠ "condition" ∧ key ≠ "state.zHaveSME" ∧ key ≠ "VL") :
    ExecutionWrites.eval (InnerPaths.frame m s) false (ask key) = m.read s key [] := by
  simp [ExecutionWrites.eval,InnerPaths.frame,plain]

theorem missing {σ : Type} (m : InnerPaths.Machine σ) (s : Store σ) {key : String} {b : Bool}
    (plain : key ≠ "condition" ∧ key ≠ "state.zHaveSME" ∧ key ≠ "VL")
    (said : m.read s key [] = ExecutionWrites.bit b) :
    InnerPaths.holds m s false (.bin .eq (ask key) InnerPaths.e0) = !b := by
  have one := value m s plain
  rw [said] at one
  unfold InnerPaths.holds
  rw [ExecutionWrites.eval.eq_def]
  simp only [one]
  cases b <;> rfl

theorem direct {σ : Type} (m : InnerPaths.Machine σ) (s : Store σ) {key : String}
    (plain : key ≠ "condition" ∧ key ≠ "state.zHaveSME" ∧ key ≠ "VL") :
    InnerPaths.holds m s false (ask key) = ExecutionWrites.test (m.read s key []) := by
  unfold InnerPaths.holds
  rw [value m s plain]

/-- A path that raises one exception when a condition holds, before its only call. -/
theorem raise_one {σ : Type} (m : InnerPaths.Machine σ) (s : Store σ) (q : ExecutionWrites.Expr) (f : Fault) :
    InnerPaths.follow m ⟨[⟨q,.raise f⟩],[]⟩ false (.call 0) s =
      (s,if InnerPaths.holds m s false q then .exception f else .out (.call 0)) := by
  cases h : InnerPaths.holds m s false q <;>
    simp [InnerPaths.follow,InnerPaths.source,InnerPaths.sourceAction,InnerPaths.encode,InnerPaths.checkArm,h]

theorem raise_two {σ : Type} (m : InnerPaths.Machine σ) (s : Store σ) (p q : ExecutionWrites.Expr) (e f : Fault) :
    InnerPaths.follow m ⟨[⟨p,.raise e⟩,⟨q,.raise f⟩],[]⟩ false (.call 0) s =
      (s,if InnerPaths.holds m s false p then .exception e else
        if InnerPaths.holds m s false q then .exception f else .out (.call 0)) := by
  cases h : InnerPaths.holds m s false p <;> cases k : InnerPaths.holds m s false q <;>
    simp [InnerPaths.follow,InnerPaths.source,InnerPaths.sourceAction,InnerPaths.encode,InnerPaths.checkArm,h,k]

theorem gates : InnerPaths.e2249 = .bin .eq (ask "state.zHaveFlagManipulateExt") InnerPaths.e0 ∧
    InnerPaths.e1716 = .bin .eq (ask "state.zHaveFlagFormatExt") InnerPaths.e0 ∧
    InnerPaths.e642 = .bin .eq (ask "state.zHavePANExt") InnerPaths.e0 ∧ InnerPaths.e243 = ask "in_it" :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem query_num (a : Environment α) (k : Encoding) (s : Store (World α)) {key : String}
    (known : InnerObserve.table.names.lookup key = some k.feature)
    (plain : key ≠ "condition" ∧ key ≠ "state.zHaveSME" ∧ key ≠ "VL") (l : InnerLengths.State) :
    InnerPaths.holds {InnerEntry.view a k.index false with lengths := l} s false (.bin .eq (ask key) InnerPaths.e0) =
      !InnerObserve.query a.boot false k.feature :=
  missing _ s plain (asked a k.index s key k.feature known)

theorem sail_run (a : Environment α) (k : Encoding) (s : Store (World α)) :
    InnerEntry.run a k.index s false = (s,verdict a s k) := by
  unfold InnerEntry.run enter
  rw [selected a k]
  obtain ⟨g1,g2,g3,g4⟩ := gates
  obtain ⟨b1,b2,b3,b4,b5⟩ := rows
  have flip : ∀ (b : Bool) (e : Fault), (if (!b) = true then Decision.exception e else .out (.call 0)) =
      if b = true then .out (.call 0) else .exception e := by
    intro b e; cases b <;> rfl
  cases k with
  | cfinv =>
    rw [show bodyAt Encoding.cfinv.index = _ from b1,g1,raise_one,query_num a .cfinv s (by decide) (by decide),flip]
    rfl
  | axflag =>
    rw [show bodyAt Encoding.axflag.index = _ from b2,g2,raise_one,query_num a .axflag s (by decide) (by decide),flip]
    rfl
  | xaflag =>
    rw [show bodyAt Encoding.xaflag.index = _ from b3,g2,raise_one,query_num a .xaflag s (by decide) (by decide),flip]
    rfl
  | a1 =>
    rw [show bodyAt Encoding.a1.index = _ from b4,g3,raise_one,query_num a .a1 s (by decide) (by decide),flip]
    rfl
  | t1 =>
    rw [show bodyAt Encoding.t1.index = _ from b5,g3,g4,raise_two,query_num a .t1 s (by decide) (by decide),flip,
      direct _ s (by decide)]
    have it := asked_it a Encoding.t1.index s
    change (s,if ExecutionWrites.test ((InnerEntry.view a Encoding.t1.index false).read s "in_it" []) = true then _ else _) = _
    rw [it]
    unfold verdict reply
    by_cases zero : a.bank s.state.2 "in_it" [] = 0
    · simp [zero,ExecutionWrites.test]
      rfl
    · simp [zero,ExecutionWrites.test]

theorem decision (a : Environment α) (k : Encoding) (s : Store (World α)) (c : Bool) :
    InnerEntry.run a k.index s c = (s,verdict a s k) := by
  cases c
  · exact sail_run a k s
  · exact (InnerEntry.same a k.index s).trans (sail_run a k s)

/-! ### The pinned operand of each body -/

theorem lone (x : OperandClosure.Context) (slot : ExecutionOperands.Slot) (closed : OperandPlan.ordinary slot = true)
    (p : OperandCorpus.Program) (one : p = ([],[.base slot closed])) (ok : admissible x p) (c : Bool) :
    invoke x p ok c = some [ExecutionOperands.source x.frame.word () slot] := by
  subst one
  obtain ⟨vs,_,agree⟩ := OperandPlan.complete_row x [] ok.choose _ ok.choose_spec
  have first : some [ExecutionOperands.source x.frame.word () slot] = some vs := agree false
  exact (agree c).trans first.symm

theorem alone {s t : OperandSites.Site} (site : s = t) (free : t.gated = false) {slot : ExecutionOperands.Slot}
    (closed : OperandPlan.ordinary slot = true) (one : t.program = ([],[.base slot closed])) (r : Registers)
    (ok : OperandSites.atCall s r) (c : Bool) :
    OperandSites.evaluate s r ok c = some (.invoke [ExecutionOperands.source r.word.toNat () slot]) := by
  subst site
  unfold OperandSites.evaluate
  rw [dif_pos (by simp [OperandSites.gate,OperandSites.passed,free]),lone _ slot closed _ one]
  rfl

theorem sites (k : Encoding) : ∃ bound, lookup (decoder k.index) ⟨0,bound⟩ =
    ⟨false,match k with | .a1 => 4236 | .t1 => 4237 | _ => 4064⟩ := by
  cases k <;> exact ⟨by decide,by kernel_refl⟩

theorem programs : (⟨false,4064⟩ : OperandSites.Site).program = ([],[.base .unit rfl]) ∧
    (⟨false,4236⟩ : OperandSites.Site).program = ([],[.base (.bits ⟨9,1,by decide,by decide⟩) rfl]) ∧
    (⟨false,4237⟩ : OperandSites.Site).program = ([],[.base (.bits ⟨3,1,by decide,by decide⟩) rfl]) :=
  ⟨by kernel_refl,by kernel_refl,by kernel_refl⟩

def operand (w : BitVec 32) : Encoding → Scalar.Arg
  | .a1 => .word 1 (Encoding.bit w .a1).toNat
  | .t1 => .word 1 (Encoding.bit w .t1).toNat
  | _ => .unit

/-- The pinned operand table gives each body the operand that `Encoding.effect`
uses, in both the Sail and the compiled reading. -/
theorem operands (k : Encoding) (r : Registers) (bound : 0 < (decoder k.index).count)
    (ok : OperandSites.atCall (lookup (decoder k.index) ⟨0,bound⟩) r) (c : Bool) :
    OperandSites.evaluate (lookup (decoder k.index) ⟨0,bound⟩) r ok c = some (.invoke [operand r.word k]) := by
  obtain ⟨_,site⟩ := sites k
  obtain ⟨p0,p1,p2⟩ := programs
  cases k with
  | a1 =>
    rw [alone site rfl _ p1]
    simp [ExecutionOperands.source,ExecutionOperands.slice,operand,Encoding.bit,BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
  | t1 =>
    rw [alone site rfl _ p2]
    simp [ExecutionOperands.source,ExecutionOperands.slice,operand,Encoding.bit,BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
  | cfinv => rw [alone site rfl _ p0]; rfl
  | axflag => rw [alone site rfl _ p0]; rfl
  | xaflag => rw [alone site rfl _ p0]; rfl

/-! ### The compiled decoders follow that decision -/

/-- A call runs the body. A Sail exception returns with the exception
pending. A failed assertion stops the process. -/
def Follows (l : Space) (h : Heap) (m : Machine) (s : Strings) (w : BitVec 32) (k : Encoding) (d : Decision)
    (out : Res (Option (Val Nat) × State)) : Prop :=
  match d with
  | .out (.call 0) => Ends (setup l h m s).room (Called l h m s (k.effect w m.regs) k.feature.val k.writes) out
  | .exception (.error kind text span) =>
    text = "" ∧ Ends (setup l h m s).room (fun t => ∃ n, Threw l h m s n kind span t) out
  | .exception (.failed _) => ∃ e, out = .error e ∧
      (e = .aborted ∨ (e = .exhausted ∨ e = .placement) ∧ ¬ (setup l h m s).room)
  | _ => False

/-- The machine has the feature vector that the model start computes. -/
def Boots (a : Environment α) (m : Machine) : Prop :=
  ∀ i : Fin 258, m.feature i.val = InnerObserve.query a.boot false i

/-- For the T32 decoder: `InITBlock` has a result, and it is the reply that
the Sail path asks for. -/
def Answers (a : Environment α) (s : Store (World α)) (m : Machine) (k : Encoding) : Prop :=
  k = .t1 → ∃ b, block m = some b ∧ reply a s = if b then 1 else 0

section
variable {l : Space} {base : Nat → Nat} (link : Linked l base) {h : Heap} {m : Machine} {s : Strings}
  (shows : Shows l h m s) (owns : Owns l m s) (grants : Granted l m s) {g : Gmp} (law : Lawful l g)

theorem keeps_more {l : Space} {h k : Heap} {xs ys : List Nat} (sub : ∀ i ∈ xs, i ∈ ys) (keep : Keeps l xs h k) :
    Keeps l ys h k := fun x live out => keep x live fun i mem => out i (sub i mem)

theorem spells (k : Encoding) : k.text ∈ [12,13,14,15,16,17] ∧ chars k.text = spelled k.span := by
  cases k <;> decide

include link shows owns grants law

theorem decided (w : BitVec 32) (k : Encoding) {x : Word}
    (run : Decided m s k w (Run l.known k.name x (initial m s))) :
    Follows l h m s w k (if m.feature k.feature.val then .out (.call 0) else .exception (.error "Undefined" "" k.span))
      (Compiled l g k.name x h m s) := by
  obtain ⟨slots,written,sub,run⟩ := run
  have out := returned link shows owns grants law run
  cases hit : m.feature k.feature.val with
  | true =>
    simp only [hit,if_true] at out ⊢
    exact out.mono fun t sim => by
      have ok := called grants sim
      exact {ok with keeps := keeps_more sub ok.keeps}
  | false =>
    simp only [hit,Bool.false_eq_true,if_false] at out ⊢
    exact ⟨rfl,out.mono fun t sim => ⟨_,threw .undefined (spells k).1 (spells k).2 sim⟩⟩

/-- For every instruction word, machine state, heap, stack and heap
placement and lawful GMP, each compiled decoder does what pinned Sail
decides. The run also leaves the prior state of the Sail path unchanged. -/
theorem follows (a : Environment α) (boots : Boots a m) {k : Encoding} {x : Word} (pass : Passes a.regs.word k x)
    (z : Store (World α)) (answers : Answers a z m k) (c : Bool) :
    (InnerEntry.run a k.index z c).1 = z ∧
      Follows l h m s a.regs.word k (InnerEntry.run a k.index z c).2 (Compiled l g (decoder k.index).name x h m s) := by
  rw [decision a k z c,named]
  refine ⟨rfl,?_⟩
  unfold verdict
  rw [← boots k.feature]
  cases pass with
  | cfinv =>
    rw [if_neg (by simp)]
    exact decided link shows owns grants law _ .cfinv (cfinv_blocks m s l.known _ x)
  | axflag =>
    rw [if_neg (by simp)]
    exact decided link shows owns grants law _ .axflag (axflag_blocks m s l.known _ x)
  | xaflag =>
    rw [if_neg (by simp)]
    exact decided link shows owns grants law _ .xaflag (xaflag_blocks m s l.known _ x)
  | a1 =>
    rw [if_neg (by simp)]
    exact decided link shows owns grants law _ .a1 (a1_blocks m s l.known _)
  | t1 =>
    obtain ⟨b,answer,said⟩ := answers rfl
    have run := t1_blocks m s l.known a.regs.word _ answer
    rw [said]
    cases b with
    | true =>
      obtain ⟨n,slots,run⟩ := run
      rw [if_pos (by simp)]
      exact ⟨rfl,(returned link shows owns grants law run).mono fun t sim =>
        ⟨n,threw .unpredictable (by decide) (by decide) sim⟩⟩
    | false =>
      rw [if_neg (by simp)]
      exact decided link shows owns grants law _ .t1 run

/-- Without AArch64 support in the feature vector, `UsingAArch32` asserts
AArch32 state. The T32 decoder of SETPAN then stops the process. -/
theorem asserts (w : BitVec 32) (never : block m = none) :
    ∃ e, Compiled l g (decoder Encoding.t1.index).name (wide (Encoding.bit w .t1)) h m s = .error e ∧
      (e = .aborted ∨ (e = .exhausted ∨ e = .placement) ∧ ¬ (setup l h m s).room) := by
  have run := t1_blocks m s l.known w _ never
  rw [named]
  exact stopped link shows owns grants law run
end

/-- The pinned Sail path has no such stop. It asks its environment for the
result of `InITBlock` and takes any answer, so `Answers` is needed. -/
theorem path_never_stops (a : Environment α) (z : Store (World α)) (c : Bool) (span : String) :
    (InnerEntry.run a Encoding.t1.index z c).2 ≠ .exception (.failed span) := by
  rw [decision]
  unfold verdict
  split
  · simp
  · split <;> simp

/-- Registers of the operand proofs that agree with the machine. -/
structure Same (r : Registers) (m : Machine) : Prop where
  aarch32 : r.aarch32 = (m.nrw == 1)
  t : r.t = (m.thumb == 1)
  it : r.it = m.it
  features : ∀ i : Fin 4, r.features.getLsbD i = m.feature (4 + i)

/-- `block` is the result of `InITBlock` in the earlier operand proofs. -/
theorem block_sail {r : Registers} {m : Machine} (same : Same r m) : block m = InnerPrimitive.inIT r false := by
  have f0 := same.features 0
  have f1 := same.features 1
  have f2 := same.features 2
  have f3 := same.features 3
  have both : ∀ b : BitVec 1, b = 0 ∨ b = 1 := by decide
  simp only [InnerPrimitive.inIT,ExecutionHelpers.supports,same.aarch32,same.t,same.it]
  change r.features.getLsbD 0 = m.feature 4 at f0
  change r.features.getLsbD 1 = m.feature 5 at f1
  change r.features.getLsbD 2 = m.feature 6 at f2
  change r.features.getLsbD 3 = m.feature 7 at f3
  rw [f0,f1,f2,f3]
  unfold block
  rcases both m.nrw with n | n <;> rcases both m.thumb with t | t <;> rw [n,t] <;>
    cases m.feature 4 <;> cases m.feature 5 <;> cases m.feature 6 <;> cases m.feature 7 <;> rfl

/-- After every T32 fetch of a 16-bit instruction the assertion holds. -/
theorem fetched {r : Registers} {m : Machine} (same : Same r m) (f : InnerPrimitive.Fetch)
    (hit : InnerPrimitive.T16 r f) : block m = some ((r.aarch32 && r.t) && (r.it.toNat % 16 != 0)) := by
  rw [block_sail same]
  exact InnerPrimitive.it r (InnerPrimitive.architecture r f hit).2.2.2 false

/-! ### One decoder call as a phase of the threaded machine -/

/-- Bytes of live regions outside the register cells and outside the scratch
integer, the exception record, its flag and the cell with the throw place. -/
def Outside (l : Space) (x : Nat) : Prop :=
  (∃ p ∈ l.regions, Contains p x) ∧
    ∀ i ∈ [0,1,2,3,4,5,6,7,8,10,19,26,27], ¬ Contains ⟨l.place i,width i⟩ x

/-- Any relation on the remaining state that reads only such bytes. It may
follow pointers and may be satisfied by infinitely many states. -/
structure Representation (l : Space) (τ : Type) where
  view : τ → Regs
  put : τ → Regs → τ
  read : ∀ t r, view (put t r) = r
  Rest : τ → Heap → Prop
  footprint : ∀ t r h k, (∀ x, Outside l x → k x = h x) → Rest t h → Rest (put t r) k

/-- The whole state before and after each call. -/
structure Representation.Holds {l : Space} {τ : Type} (p : Representation l τ) (t : τ) (h : Heap) (m : Machine)
    (s : Strings) : Prop where
  regs : m.regs = p.view t
  shows : Shows l h m s
  owns : Owns l m s
  rest : p.Rest t h

/-- `none` is the process stop of a failed assertion. Any other stop of the
compiled code would be `some none`. -/
def phase (l : Space) (g : Gmp) (k : Encoding) (x : Word) (h : Heap) (m : Machine) (s : Strings) : Option (Option State) :=
  match Compiled l g (decoder k.index).name x h m s with
  | .ok (_,t) => some (some t)
  | .error .aborted => none
  | .error _ => some none

section
variable {l : Space} {τ : Type} (p : Representation l τ) (h : Heap) (m : Machine) (s : Strings) (t : τ)

/-- A call puts the registers of the Sail clause and keeps everything else. -/
structure Moved (r : Regs) (n : Int) (post : State) : Prop where
  holds : p.Holds (p.put t r) post.heap {m with regs := r, scratch := n} s
  owned : ∀ q, q ∈ post.objs ↔ q ∈ held m s
  filled : Filled l post.heap
  flag : post.heap (l.place 10) = h (l.place 10)

/-- A throw keeps the registers and sets the flag. The record and the new
string name the exception and the place of the throw. -/
structure Raised (kind span : String) (post : State) : Prop where
  holds : ∃ tag n new, Names kind tag ∧ p.Holds (p.put t (p.view t)) post.heap (raised m tag n) ⟨new,s.payload⟩ ∧
    (∀ q, q ∈ post.objs ↔ q = (2,new)) ∧ new.size = (spelled span).length ∧
    ∀ i, i < (spelled span).length → post.heap (new.base + i) = some (UInt8.ofNat ((spelled span).getD i 0))
  unit : Stored post.heap (l.place 26 + 8) 4 0
  filled : Filled l post.heap
  flag : post.heap (l.place 10) = some 1
end

/-- With free stack and heap and a limb in the scratch integer, every call
has the result of the Sail decision and restores the whole relation. -/
theorem duty {l : Space} {τ : Type} (p : Representation l τ) {base : Nat → Nat} (link : Linked l base) {h : Heap}
    {m : Machine} {s : Strings} (grants : Granted l m s) {g : Gmp} (law : Lawful l g)
    (room : (setup l h m s).room) {t : τ} (holds : p.Holds t h m s) (a : Environment α) (boots : Boots a m)
    {k : Encoding} {x : Word} (pass : Passes a.regs.word k x) (z : Store (World α)) (answers : Answers a z m k)
    (c : Bool) :
    match (InnerEntry.run a k.index z c).2 with
    | .out (.call 0) => ∃ post, phase l g k x h m s = some (some post) ∧
        Moved p h m s t (k.effect a.regs.word (p.view t)) k.feature.val post
    | .exception (.error kind _ span) => ∃ post, phase l g k x h m s = some (some post) ∧
        Raised p m s t kind span post
    | _ => False := by
  have out := (follows link holds.shows holds.owns grants law a boots pass z answers c).2
  rw [decision] at out ⊢
  revert out
  have throw : ∀ kind span, Follows l h m s a.regs.word k (.exception (.error kind "" span))
      (Compiled l g (decoder k.index).name x h m s) →
      ∃ post, phase l g k x h m s = some (some post) ∧ Raised p m s t kind span post := by
    intro kind span out
    obtain ⟨post,ran,n,got⟩ := out.2.returns room
    obtain ⟨tag,new,name,size,shown,own,objs,bytes⟩ := got.state
    have outside : ∀ x, Outside l x → post.heap x = h x := fun x away =>
      got.keeps x away.1 fun i mem => away.2 i (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
        omega)
    exact ⟨post,by simp only [phase,ran],
      ⟨tag,n,new,name,⟨by rw [p.read]; exact holds.regs,shown,own,p.footprint t _ h _ outside holds.rest⟩,
        objs,size,bytes⟩,got.unit,got.filled room,
      (byte_stored (h := post.heap) (a := l.place 10) (x := 1) (by decide)).mpr shown.pending⟩
  unfold verdict
  split
  · exact throw _ _
  · split
    · intro out
      obtain ⟨post,ran,got⟩ := Ends.returns out room
      have small : ∀ i ∈ k.writes, i ∈ [0,1,2,3,4,5,6,7,8,10,19,26,27] := by cases k <;> decide
      have outside : ∀ x, Outside l x → post.heap x = h x := fun x away =>
        got.keeps x away.1 fun i mem => away.2 i (small i mem)
      refine ⟨post,by simp only [phase,ran],⟨by rw [p.read],by rw [← holds.regs]; exact got.shows,
        ⟨holds.owns.positive,holds.owns.dark,holds.owns.away,holds.owns.both⟩,
        p.footprint t _ h _ outside holds.rest⟩,got.owned,got.filled room,?_⟩
      obtain ⟨bs,gotb,eqb⟩ := got.shows.pending
      obtain ⟨cs,gotc,eqc⟩ := holds.shows.pending
      exact SemanticsBodies.same_bytes (t := .i8) gotc gotb (eqb.trans eqc.symm) (l.place 10)
        ⟨Nat.le_refl _,Nat.lt_succ_self _⟩
    · exact throw _ _

/-- After a throw the new state meets every memory premise of the next call,
for any later replies of the allocator. -/
theorem again {l : Space} {m : Machine} {n : Int} {tag : Fin 8} {kind : String} (name : Names kind tag)
    (new payload : Span) (later : Nat → Option Nat) :
    Granted {l with grant := fun i => if i = 0 then some new.base else later i} (raised m tag n) ⟨new,payload⟩ := by
  have none_own : (raised m tag n).owns = false := by cases name <;> rfl
  intro q mem
  simp [held,none_own] at mem
  subst mem
  rfl

/-! ### Every premise together -/

/-- The machine with the feature vector that the model start computes. -/
def booted (a : Environment α) (m : Machine) : Machine :=
  {m with feature := fun i => if h : i < 258 then InnerObserve.query a.boot false ⟨i,h⟩ else false}

/-- The environment with one answer about the IT block. -/
def told (a : Environment α) (b : Bool) : Environment α :=
  {a with bank := fun s key args => if key = "in_it" then (if b then 1 else 0) else a.bank s key args}

/-- A representation that keeps every byte outside the written cells. -/
def whole (l : Space) : Representation l (Regs × Heap) where
  view t := t.1
  put t r := (r,t.2)
  read _ _ := rfl
  Rest t h := ∀ x, Outside l x → h x = t.2 x
  footprint _ _ _ _ same rest := fun x away => (same x away).trans (rest x away)

/-- For every environment, state with a scratch integer of one limb, prior
path state and reply of `llvm.objectsize`, a layout, a heap and a GMP satisfy
every premise of `follows` and `duty`. For the T32 decoder `InITBlock` must
have a result. The environment keeps its start and its registers. -/
theorem instances (a : Environment α) (m : Machine) (bound : m.scratch.natAbs < 2^64) (known : Bool) (k : Encoding)
    (z : Store (World α)) (live : k = .t1 → ∃ b, block (booted a m) = some b) :
    ∃ (e : Environment α) (l : Space) (base : Nat → Nat) (h : Heap) (s : Strings) (g : Gmp) (x : Word)
      (p : Representation l (Regs × Heap)) (t : Regs × Heap),
      e.boot = a.boot ∧ e.regs = a.regs ∧ l.known = known ∧ Linked l base ∧ Shows l h (booted a m) s ∧
      Owns l (booted a m) s ∧ Granted l (booted a m) s ∧ Lawful l g ∧ (setup l h (booted a m) s).room ∧
      p.Holds t h (booted a m) s ∧ Boots e (booted a m) ∧ Passes e.regs.word k x ∧ Answers e z (booted a m) k := by
  obtain ⟨l,base,h,s,g,same,link,shows,owns,grants,law,room⟩ :=
    SemanticsFlagInstance.premises (booted a m) bound known
  have pass : ∃ x, Passes a.regs.word k x := by
    cases k
    · exact ⟨0,.cfinv 0⟩
    · exact ⟨0,.axflag 0⟩
    · exact ⟨0,.xaflag 0⟩
    · exact ⟨_,.a1⟩
    · exact ⟨_,.t1⟩
  obtain ⟨x,pass⟩ := pass
  refine ⟨told a ((block (booted a m)).getD false),l,base,h,s,g,x,whole l,(m.regs,h),rfl,rfl,same,link,shows,owns,
    grants,law,room,⟨rfl,shows,owns,fun _ _ => rfl⟩,fun i => ?_,pass,fun t32 => ?_⟩
  · simp only [booted,i.isLt,dif_pos]
    rfl
  · obtain ⟨b,some_⟩ := live t32
    exact ⟨b,some_,by simp [reply,told,some_]⟩

#print axioms named
#print axioms rows
#print axioms selected
#print axioms asked
#print axioms asked_it
#print axioms value
#print axioms missing
#print axioms direct
#print axioms raise_one
#print axioms raise_two
#print axioms gates
#print axioms query_num
#print axioms sail_run
#print axioms decision
#print axioms lone
#print axioms alone
#print axioms sites
#print axioms programs
#print axioms operands
#print axioms keeps_more
#print axioms spells
#print axioms decided
#print axioms follows
#print axioms asserts
#print axioms path_never_stops
#print axioms block_sail
#print axioms fetched
#print axioms duty
#print axioms again
#print axioms instances
end NiuePay.SemanticsFlagDecoder
