-- The MOVN offset, four vector stores, ADDS and B.NE are the exact
-- countdown shared with the empty Text constructor, at a different PC.
def fillCost (ws : Array Nat) : Option Nat := do
  let initial ← ws[21]?
  let adds ← ws[28]?
  guard (initial &&& 0xffe0001f == 0x9280000a && adds &&& 0xffc003ff == 0xb100014a)
  guard (ws.extract 22 28 == #[0x6f00e400,0x8b0a012b,0x3dbff160,0x3dbff560,0x3dbff960,0x3dbffd60])
  guard ((← decode cfg false base (base+4*ws.size) (base+116) (← ws[29]?)) == .choose (base+120) (base+92))
  guard ((← ws[29]?) % 16 == 1)
  let rounds ← EmptyProgress.rounds (BitVec.ofNat 64 (bits adds 10 12)) 1023 (~~~BitVec.ofNat 64 (bits initial 5 16))
  return 2+7*rounds

theorem fill : fillCost code = some 7163 := by decide +kernel

theorem stuckFill : fillCost (code.set! 28 0xb100014a) = none := by decide +kernel

def readAt (p : Nat) : Option Transfer := do
  guard (base ≤ p && p < base+4*code.size && (p-base)%4 == 0)
  decode cfg false base (base+4*code.size) p (← code[(p-base)/4]?)

def discharged {P : Prop} (_ : P) := P

-- A call step carries its own loan witnesses and callee completion proof.
-- Its bound accounts for the BL as well as all callee instructions.
inductive Returns (child : Nat → Nat → Nat → Prop) (guardObserved : Prop) : Nat → Nat → Prop where
  | ret {p} (at_p : readAt p = some .ret) : Returns child guardObserved p 1
  | next {p q cap} (at_p : readAt p = some (.go q)) (rest : Returns child guardObserved q cap) :
      Returns child guardObserved p (1+cap)
  | branch {p a b ca cb} (at_p : readAt p = some (.choose a b)) (fall : Returns child guardObserved a ca)
      (jump : Returns child guardObserved b cb) : Returns child guardObserved p (1+max ca cb)
  | call {p dest q c k} (at_p : readAt p = some (.call dest q)) (run : child p dest c)
      (rest : Returns child guardObserved q k) : Returns child guardObserved p (1+c+k)
  | zeroed {cap steps} (phase : fillCost code = some steps) (rest : Returns child guardObserved (base+120) cap) :
      Returns child guardObserved (base+84) (steps+cap)
  | guardPassed {cap} (branch : readAt guardBranch = some (.choose guardNext guardFail))
      (observed : guardObserved) (rest : Returns child guardObserved guardNext cap) :
      Returns child guardObserved guardBranch (1+cap)
