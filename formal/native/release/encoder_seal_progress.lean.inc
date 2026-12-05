structure Loans where
  out : BitVec 64
  schema : BitVec 64
  cap : BitVec 64
  schemaLen : BitVec 64
  stack : BitVec 64
  pos : BitVec 64
  alignment : BitVec 64
  checksum : BitVec 64
  headerStack : BitVec 64
  headerSchemaStack : BitVec 64
  schemaBytes : BitVec 128

def valid (b : Loans) (l : Fin 3) :=
  SealPaths.valid b.out b.schema 0 (b.stack+16) b.stack 0 b.cap b.schemaLen 0 b.pos
    b.alignment (.ofNat 64 l.val) b.checksum

def calleeDone (b : Loans) (l : Fin 3) :=
  SealFrame.Done b.out b.schema 0 (b.stack+16) b.stack 0 b.cap b.schemaLen 0 b.pos
    b.alignment (.ofNat 64 l.val) b.checksum b.headerStack b.headerSchemaStack b.schemaBytes

theorem validFor (b : Loans) (l : Fin 3) (h : valid b 0 = true) : valid b l = true := by
  have tags : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases tags with rfl | rfl | rfl <;> exact h

theorem nativeReturns (b : Loans) (a : Args) (loans : valid b 0 = true) :
    (execute raw a 30 base {} = some .refused) ∨
    (execute raw a 30 base {} = some (.forwarded (effective a.layout a.marked).val) ∧
     calleeDone b (effective a.layout a.marked)) := by
  rcases a with ⟨l,f,m,z⟩
  rw [shape]
  by_cases reject : (f || !z) = true
  · exact Or.inl (by simp [reject])
  · right
    exact ⟨by simp [reject], SealFrame.nativeReturns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (validFor b _ loans)⟩

-- Replaying the real call prefix on the BL-to-self-branch mutant exhausts the instruction budget.
theorem stuckCall : execute (raw.set! callIndex 0x14000000) ⟨0,false,false,true⟩ 30 base {} = none := by decide +kernel
