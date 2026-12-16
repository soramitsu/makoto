import PushHeaders

/-!
On the successful allocation edge, the caller copies eight full
headers from SP+416 to SP+224. X8 and Q0 retain the first two loads
until the last two stores. Each intermediate pair of instructions
reads from the memory left by its predecessors. X19 must still hold
the address set at word 13 after the call to the allocator.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher.Copy
open NiuePay.Batch ColumnMemory ClosureMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option format.width 200

private structure Move where
  vector : Bool
  reg : Nat
  src : Nat × Nat
  dst : Nat × Nat

private def Move.width (op : Move) := if op.vector then 16 else 8

-- Encode the signed byte displacements for LDUR/STUR Q and the
-- unsigned scaled displacements for LDR/STR X.
private def encode (op : Move) (load : Bool) :=
  let arg := if load then op.src else op.dst
  let access := if op.vector then 0x3c800000 + arg.2*4096
    else 0xf9000000 + arg.2/8*1024
  access + (if load then 0x400000 else 0) + arg.1*32 + op.reg

private def destBase := 224
private def sourceBase := 416
private def relative (arg : Nat × Nat) :=
  (if arg.1 = 19 then destBase else if arg.1 = 9 then sourceBase else 0) + arg.2

private def first : Move := ⟨false,8,(31,416),(31,224)⟩
private def pair : Move := ⟨true,0,(19,200),(31,232)⟩
private def quad (k : Nat) : Move :=
  ⟨true,1,(9,k),if k = 24 then (31,248) else (19,k)⟩
private def middle : List Move :=
  [quad 136,quad 152,quad 168,⟨false,10,(31,600),(31,408)⟩,
   quad 72,quad 88,quad 104,quad 120,quad 24,quad 40,quad 56]

private def order := middle ++ [first,pair]

private def addSP (reg k : Nat) := 0x91000000 + k*1024 + 31*32 + reg
private def emitted :=
  [addSP 9 sourceBase] ++ middle.flatMap (fun op => [encode op true,encode op false]) ++
    [encode first false,encode pair false]

private def held (op : Move) := op.reg == 8 || op.reg == 0

theorem matched :
    Boundary.Image.caller[13]? = some (addSP 19 destBase) ∧
    (Boundary.Image.caller.drop 21).take 2 = [encode first true,encode pair true] ∧
    (Boundary.Image.caller.drop 25).take 25 = emitted ∧ order.length = 13 ∧
    held first = true ∧ held pair = true ∧
    middle.all (fun op => !held op && (if op.vector then op.reg == 1 else op.reg == 10)) = true :=
  by decide +kernel

private def transfer (m : Memory) (sp : Word) (prev : Memory) (op : Move) : Memory :=
  let src := if held op then m else prev
  let dst := offset sp (relative op.dst)
  fun q => if dst.toNat ≤ q.toNat ∧ q.toNat < dst.toNat + op.width then
    src (offset sp (relative op.src + (q.toNat - dst.toNat)))
  else prev q

def run (m : Memory) (sp : Word) : Memory := order.foldl (transfer m sp) m

private def Valid (op : Move) :=
  224 ≤ relative op.dst ∧ relative op.dst + op.width ≤ 416 ∧
  relative op.src = relative op.dst + 192

private theorem valid : ∀ op ∈ order, Valid op := by
  simp only [order,middle,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  intro op h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl) <;>
    unfold Valid <;> decide

private def Hit (k : Nat) (op : Move) :=
  relative op.dst ≤ 224+k ∧ 224+k < relative op.dst + op.width

private theorem covered (k : Nat) (hk : k < 192) : ∃ op ∈ order, Hit k op := by
  simp only [order,middle,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    or_and_right,exists_or,exists_eq_left]
  simp only [Hit,quad,first,pair,Move.width,relative,destBase,sourceBase]
  simp <;> omega

variable {sp : Word} {m prev : Memory}

theorem separate (fit : sp.toNat + 608 ≤ 2^64) :
    (vectorArea (offset sp 224)).separate (vectorArea (offset sp 416)) := by
  left
  change (offset sp 224).toNat + 192 ≤ (offset sp 416).toNat
  rw [position (by omega),position (by omega)]
  omega

private def Preserves (m prev : Memory) (sp : Word) :=
  ∀ q : Word, ¬(vectorArea (offset sp 224)).contains q → prev q = m q

private theorem preserved {op : Move} (fit : sp.toNat + 608 ≤ 2^64)
    (keep : Preserves m prev sp) (ok : Valid op) :
    Preserves m (transfer m sp prev op) sp := by
  intro q miss
  obtain ⟨lo,hi,_⟩ := ok
  have past := keep q miss
  change ¬((offset sp 224).toNat ≤ q.toNat ∧ q.toNat < (offset sp 224).toNat + 192) at miss
  rw [position (by omega)] at miss
  simp only [transfer]
  rw [position (by omega),if_neg (by omega)]
  exact past

theorem outside (m : Memory) (fit : sp.toNat + 608 ≤ 2^64)
    (q : Word) (miss : ¬(vectorArea (offset sp 224)).contains q) : run m sp q = m q := by
  suffices ∀ ops : List Move, (∀ op ∈ ops, Valid op) →
      ∀ prev, Preserves m prev sp → Preserves m (ops.foldl (transfer m sp) prev) sp from
    this order valid m (fun _ _ => rfl) q miss
  intro ops
  induction ops with
  | nil => exact fun _ _ h => h
  | cons op ops ih =>
    intro all prev keep
    exact ih (fun o h => all o (List.mem_cons_of_mem _ h)) _
      (preserved fit keep (all op List.mem_cons_self))

private theorem written (fit : sp.toNat + 608 ≤ 2^64)
    (k : Nat) (hk : k < 192) (ops : List Move) (ok : ∀ op ∈ ops, Valid op)
    (keep : Preserves m prev sp)
    (prior : (∃ op ∈ ops, Hit k op) ∨ prev (offset sp (224+k)) = m (offset sp (416+k))) :
    ops.foldl (transfer m sp) prev (offset sp (224+k)) = m (offset sp (416+k)) := by
  induction ops generalizing prev with
  | nil => simpa using prior
  | cons op ops ih =>
    have current := ok op List.mem_cons_self
    apply ih (fun o h => ok o (List.mem_cons_of_mem _ h)) (preserved fit keep current)
    obtain ⟨lo,hi,src⟩ := current
    by_cases hit : Hit k op
    · right
      unfold Hit at hit
      simp only [transfer]
      rw [position (by omega),position (by omega),if_pos (by omega)]
      rw [show relative op.src + (sp.toNat + (224+k) - (sp.toNat + relative op.dst)) =
        416+k by omega]
      split
      · rfl
      · apply keep
        change ¬((offset sp 224).toNat ≤ (offset sp (416+k)).toNat ∧
          (offset sp (416+k)).toNat < (offset sp 224).toNat + 192)
        rw [position (by omega),position (by omega)]
        omega
    · rcases prior with ⟨other,mem,seen⟩|done
      · rcases List.mem_cons.mp mem with eq|later
        · exact (hit (eq ▸ seen)).elim
        · exact .inl ⟨other,later,seen⟩
      · right
        unfold Hit at hit
        simp only [transfer]
        rw [position (by omega),position (by omega),if_neg (by omega)]
        exact done

theorem bytes (m : Memory) (fit : sp.toNat + 608 ≤ 2^64) (k : Nat) (hk : k < 192) :
    run m sp (offset (offset sp 224) k) = m (offset (offset sp 416) k) := by
  have flat (n : Nat) : offset (offset sp n) k = offset sp (n+k) := by
    simp [offset,BitVec.add_assoc,BitVec.ofNat_add]
  rw [flat,flat]
  exact written fit k hk order valid (fun _ _ => rfl) (.inl (covered _ hk))

theorem ready {v : Vectors} {b : Bases} (fit : sp.toNat + 608 ≤ 2^64)
    (aligned : sp.toNat % 8 = 0) (src : LiveHeaders m (offset sp 416) v b) :
    LiveHeaders (run m sp) (offset sp 224) v b := by
  have addr : (offset sp 224).toNat = sp.toNat + 224 := position (by omega)
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro c hc i hi
    rw [bytes m fit _ (by omega)]
    exact src.capacities c hc i hi
  · intro c hc i hi
    rw [bytes m fit _ (by omega)]
    exact src.data c hc i hi
  · intro c hc i hi
    rw [bytes m fit _ (by omega)]
    exact src.sizes c hc i hi

#print axioms matched
#print axioms separate
#print axioms outside
#print axioms bytes
#print axioms ready
end NiuePay.A64.Deferred.Capture.Projection.Pusher.Copy
