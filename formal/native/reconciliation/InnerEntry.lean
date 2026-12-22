import InnerMaskRealized
import InnerExpandRealized
import InnerPrimitiveRows

/-! Qualification conditions for a selected site. Restrict the T16
fetch premise to the decoders that actually need an IT observation. -/
namespace NiuePay.InnerEntry
open InnerPaths InnerChain InnerJoin OperandMachine InnerHandlers InnerRealized
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
noncomputable section

def names := InnerPrimitive.inventory.filterMap fun x =>
  match x.reason with
  | .thumb => some x.decoder
  | .lowest => none

def guards (x : InnerGuarded.Ticket) : Bool :=
  match x.mode with
  | .it => names.contains x.decoder
  | .imm3H => x.site.gated
  | _ => true

def builtins (x : InnerBuiltin.Ticket) : Bool :=
  match x.mode with
  | .it => names.contains x.decoder
  | .no15 | .vmov => x.gated
  | _ => true

def replies (x : InnerReplies.Ticket) : Bool :=
  match x.mode with
  | .it => names.contains x.decoder
  | _ => true

theorem checks : names.length = 24 ∧
    InnerGuarded.inventory.all guards = true ∧
    InnerBuiltin.table.flatten.all builtins = true ∧
    InnerReplies.table.flatten.all replies = true := by decide +kernel

variable {α : Type}

def fetch (a : Environment α) (j : Fin 3909) :=
  names.contains (decoder j).name = true → ∃ f, InnerPrimitive.T16 a.regs f

theorem it (a : Environment α) (j : Fin 3909) (h : fetch a j)
    (member : names.contains (decoder j).name = true) :
    InnerBuiltin.requires a.regs .it := by
  obtain ⟨f,hit⟩ := h member
  exact (InnerPrimitive.architecture _ f hit).2.2.2

def view (a : Environment α) (j : Fin 3909) (c : Bool) :=
  InnerPrimitive.concrete (atDecoder a j c) c

def run (a : Environment α) (j : Fin 3909) (s : Store (World α)) (c : Bool) :=
  enter (view a j c) (decoder j) (bodyAt j) a.regs (lengths a) c s

theorem same (a : Environment α) (j : Fin 3909) (s : Store (World α)) :
    run a j s true = run a j s false := by
  unfold run view
  rw [InnerPrimitive.responses,InnerRealized.state]
  exact paths _ (InnerPrimitive.paired _ (implements _ _ _ _)) _ _ _ _ _

def Passed (a : Environment α) (j : Fin 3909) (s t : Store (World α)) (i : Nat) :=
  source (view a j false) (bodyAt j).early s = .ok t ∧
  (select (decoder j) a.regs (lengths a) false).2 = .call i

theorem selected_path (a : Environment α) (j : Fin 3909) (s t : Store (World α)) (i : Nat)
    (hit : run a j s true = (t,.out (.call i))) : Passed a j s t i := by
  rw [same] at hit
  exact at_call (m := view a j false) (code := bodyAt j)
    (out := (select (decoder j) a.regs (lengths a) false).2) hit

theorem gate (a : Environment α) (j : Fin 3909) (s t : Store (World α))
    (i : Fin (decoder j).count) (hit : Passed a j s t i.val)
    (yes : (lookup (decoder j) i).gated = true) : (view a j false).lengths.passed = true := by
  have h := opened (decoder j) a.regs (lengths a) i.val hit.2
  have mem : decoder j ∈ InnerJoin.inventory := List.get_mem _ _
  rw [InnerJoin.aligned (decoder j) mem i] at yes
  rw [yes] at h
  exact h

theorem guarded (a : Environment α) (j : Fin 3909) (s t : Store (World α))
    (i : Fin (decoder j).count) (hit : Passed a j s t i.val) (entry : fetch a j)
    (x : InnerGuarded.Ticket) (mem : x ∈ InnerGuarded.inventory)
    (id : x.decoder = (decoder j).name) (site : x.site = lookup (decoder j) i)
    (code : x.code = bodyAt j) : OperandSites.atCall (lookup (decoder j) i) a.regs := by
  have tag := List.all_eq_true.mp checks.2.1 x mem
  rw [← site]
  refine InnerGuarded.available x (view a j false) s t a.regs (by rw [code]; exact hit.1) ?_
  cases h : x.mode with
  | immh => exact ⟨rfl,trivial⟩
  | imm3H =>
    simp only [guards,h,site] at tag
    exact ⟨rfl,gate a j s t i hit tag⟩
  | it =>
    simp only [guards,h,id] at tag
    exact ⟨rfl,it a j entry tag⟩
  | imm5 => exact ⟨rfl,InnerPrimitive.five _ _⟩
  | simd => exact InnerExpandRealized.environment a j x mem h id

theorem builtin (a : Environment α) (j : Fin 3909) (s t : Store (World α))
    (i : Fin (decoder j).count) (hit : Passed a j s t i.val) (entry : fetch a j)
    (b : List InnerBuiltin.Ticket) (x : InnerBuiltin.Ticket)
    (found : InnerBuiltin.table[(lookup (decoder j) i).index.val]? = some b) (mem : x ∈ b)
    (id : x.decoder = (decoder j).name) (flag : x.gated = (lookup (decoder j) i).gated)
    (code : x.code = bodyAt j) : OperandSites.atCall (lookup (decoder j) i) a.regs := by
  have tag := List.all_eq_true.mp checks.2.2.1 x
    (List.mem_flatten.mpr ⟨b,List.mem_of_getElem? found,mem⟩)
  have hsite : InnerBuiltin.site (lookup (decoder j) i).index x = lookup (decoder j) i := by
    unfold InnerBuiltin.site; rw [flag]
  rw [← hsite]
  refine InnerBuiltin.from_path _ b x found mem a.regs (view a j false) s t rfl
    (by rw [code]; exact hit.1) ?_
  cases h : x.mode <;> simp only [builtins,h,id,flag] at tag
  · trivial
  · exact it a j entry tag
  · trivial
  · trivial
  · exact gate a j s t i hit tag
  · exact gate a j s t i hit tag

theorem reply (a : Environment α) (j : Fin 3909) (s t : Store (World α))
    (i : Fin (decoder j).count) (hit : Passed a j s t i.val) (entry : fetch a j)
    (b : List InnerReplies.Ticket) (x : InnerReplies.Ticket)
    (found : InnerReplies.table[(lookup (decoder j) i).index.val]? = some b) (mem : x ∈ b)
    (id : x.decoder = (decoder j).name) (flag : x.gated = (lookup (decoder j) i).gated)
    (code : x.code = bodyAt j) : OperandSites.atCall (lookup (decoder j) i) a.regs := by
  have tag := List.all_eq_true.mp checks.2.2.2 x
    (List.mem_flatten.mpr ⟨b,List.mem_of_getElem? found,mem⟩)
  have hsite : InnerReplies.site (lookup (decoder j) i).index x = lookup (decoder j) i := by
    unfold InnerReplies.site; rw [flag]
  rw [← hsite]
  refine InnerReplies.from_path _ b x found mem a.regs (view a j false) s t rfl
    (by rw [code]; exact hit.1) ?_
  cases h : x.mode with
  | direct | width => trivial
  | it =>
    simp only [replies,h,id] at tag
    exact it a j entry tag
  | mask kind =>
    exact InnerMaskRealized.normal a j s t _ b x kind found mem code id h hit.1

#print axioms reply
#print axioms checks
#print axioms it
#print axioms same
#print axioms selected_path
#print axioms gate
#print axioms guarded
#print axioms builtin
end
end NiuePay.InnerEntry
