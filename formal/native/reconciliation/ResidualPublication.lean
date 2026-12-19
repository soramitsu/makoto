import ResidualPublicationJump

/-!
Physical.access requires each ledger store to use the next free slot.
Record the newly written slots immediately after each successful instruction,
before any later instruction can overwrite a register or touch the ledger.
An STP contributes two consecutive slots. SP-relative stores leave the
ledger cursor unchanged. Neither the store opcode nor the value is guessed
from the eventual return code.
-/
namespace NiuePay.A64.Residual.Publication
open NiuePay.Batch Adaptive
open Physical (CPU Context)
set_option autoImplicit false

abbrev LogState := Stores.Trace CPU

def record (ctx : Context) (s : LogState) (t : CPU) : LogState :=
  let first := s.cpu.writes
  let added := (List.range' first (t.writes - first)).map fun j =>
    Stores.Store.mk j ((t.out j).number ctx)
  ⟨t, s.writes ++ added⟩

def step (ctx : Context) (s : LogState) (w : Nat) : Option LogState :=
  (Physical.step ctx s.cpu w).map (record ctx s)

theorem stepProjection (ctx : Context) (s : LogState) (w : Nat) :
    (step ctx s w).map Stores.Trace.cpu = Physical.step ctx s.cpu w := by
  unfold step
  cases Physical.step ctx s.cpu w <;> rfl

def jump (ctx : Context) (s : LogState) (pc w dst : Nat)
    (yes no : LogState → Stores.Result) : Stores.Result :=
  choose ctx s.cpu pc w dst (fun t => yes ⟨t,s.writes⟩) (fun t => no ⟨t,s.writes⟩)

def sample (ctx : Context) (s : LogState) : Option LogState :=
  (Physical.sample ctx s.cpu).map (record ctx s)

def loop (ctx : Context) (h : Head) (s : LogState) : Stores.Result :=
  (Physical.loop ctx h s.cpu).map fun cut => (cut, s.writes)

def finish (ctx : Context) (s : LogState) (w : Nat) : Stores.Result :=
  (Physical.finish ctx s.cpu w).map fun cut => (cut, s.writes)


-- A successful ledger access advances one word and stores the source
-- register at exactly that index. This uses the actual access guard.
private theorem ledgerWrite {s t : CPU} {a j r : Nat}
    (register : a ≠ 31) (ledger : s.x a = .ledger)
    (store : Physical.access s a j r false false = some t) :
    j = s.writes ∧ t = {s with out := Physical.fill s.out j (s.x r), writes := j+1} := by
  unfold Physical.access at store
  simp [register, ledger, guard] at store
  split at store <;> try contradiction
  rw [Option.bind_some] at store
  split at store <;> try contradiction
  rw [Option.bind_some] at store
  split at store <;> try contradiction
  rename_i h
  exact ⟨h.1, (Option.some.inj store).symm⟩

theorem single (ctx : Context) (s : LogState) {t : CPU} {a j r : Nat}
    (register : a ≠ 31) (ledger : s.cpu.x a = .ledger)
    (store : Physical.access s.cpu a j r false false = some t) :
    (record ctx s t).writes = s.writes ++ [⟨j, (s.cpu.x r).number ctx⟩] := by
  obtain ⟨rfl, rfl⟩ := ledgerWrite register ledger store
  simp [record, Physical.fill]

-- Read both values in the pre-instruction bank. The second transfer
-- cannot clobber the first slot, even when the two registers alias.
theorem pair (ctx : Context) (s : LogState) {t u : CPU} {a j r q : Nat}
    (register : a ≠ 31) (ledger : s.cpu.x a = .ledger)
    (first : Physical.access s.cpu a j r false false = some t)
    (second : Physical.access t a (j+1) q false false = some u) :
    (record ctx s u).writes =
      s.writes ++ [⟨j, (s.cpu.x r).number ctx⟩, ⟨j+1, (s.cpu.x q).number ctx⟩] := by
  obtain ⟨rfl, rfl⟩ := ledgerWrite register ledger first
  obtain ⟨_, rfl⟩ := ledgerWrite register (by exact ledger) second
  have diff : s.cpu.writes + 1 + 1 - s.cpu.writes = 2 := by omega
  simp [record, Physical.fill, diff, List.range'_succ]

#print axioms stepProjection
#print axioms single
#print axioms pair
end NiuePay.A64.Residual.Publication
