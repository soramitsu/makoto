import SeedDraws
import SeedStores

/-!
Field sources at the final store. The two paths write different
temporary words through x21 and x23, then use common reloads. Only
the inactive payloads may be supplied from prior scratch contents.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

def nine : BitVec 256 := 0x0909090909090909090909090909090909090909090909090909090909090909

def feeRow (n f : Word) : Receipt :=
  ⟨7, .payment, Retail.month, 1, f, f, 0, n, some nine,
    none, some ⟨7, Retail.month, 1, n, f⟩⟩

def monthRow (v w : Word) : Receipt :=
  ⟨7, .maintenance, Retail.month, 1, v, w, v-w, 0, none, some (Retail.month+1), none⟩

def unused (s : State) : Encoding.Unused :=
  ⟨s.x 21, ⟨7, Retail.month, 1, s.x 24, s.x 25⟩, hashBits s⟩

private theorem slots (j : Nat) (h : j < 15) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega

variable {s : State} {base p left : Word}

private theorem payment (h : Ready s base p left) (n f : Word)
    (kind : s.x 19 = 1) (tag : s.x 23 = 1) (time : s.x 20 = 0)
    (ac : s.x 24 = n) (af : s.x 25 = f) (v : s.x 6 = f) (w : s.x 7 = f)
    (waive : s.x 4 = 0) (number : s.x 5 = n) (hash : hashBits s = nine) :
    Matches s (feeRow n f) (unused s) := by
  have acct : (s.v 2).1 = 7 := congrArg Prod.fst h.key
  have month : (s.v 2).2 = Retail.month := congrArg Prod.snd h.key
  refine ⟨?_, ?_, ?_, hash⟩
  · intro j hj
    rcases slots j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact time
    · rfl
    · exact tag
    · exact acct
    · exact month
    · exact h.revision
    · exact ac
    · exact af
    · exact acct
    · exact month
    · exact h.revision
    · exact v
    · exact w
    · exact waive
    · exact number
  · rw [kind]; rfl
  · rw [kind]; rfl

theorem feeFields (h : Ready s base p left) :
    Matches (paid s) (feeRow (quantity s) (amount s)) (unused (paid s)) := by
  have hash : (s.v 3).2 ++ (s.v 3).1 ++ (s.v 3).2 ++ (s.v 3).1 = nine := by
    rw [h.bytes]
    decide
  exact payment (kept h).1 (quantity s) (amount s) rfl rfl rfl rfl rfl rfl rfl rfl rfl hash

private theorem common (t : State) (v w : Word) (h : Ready t base p left)
    (time : t.x 21 = Retail.month+1) (effective : t.x 20 = 1)
    (absent : t.x 23 = 0) (tag : t.x 19 = 0) (ct : t.x 5 = 0)
    (fees : t.x 6 = v) (collected : t.x 7 = w) (waived : t.x 4 = v-w) :
    Matches t (monthRow v w) (unused t) := by
  have acct : (t.v 2).1 = 7 := congrArg Prod.fst h.key
  have month : (t.v 2).2 = Retail.month := congrArg Prod.snd h.key
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro j hj
    rcases slots j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact effective
    · exact time
    · exact absent
    · exact acct
    · exact month
    · exact h.revision
    · rfl
    · rfl
    · exact acct
    · exact month
    · exact h.revision
    · exact fees
    · exact collected
    · exact waived
    · exact ct
  · rw [tag]; rfl
  · rw [tag]; rfl

theorem fullFields (h : Ready s base p left) :
    Matches (charged s) (monthRow (price s) (price s)) (unused (charged s)) :=
  common (charged s) (price s) (price s) (kept h).2.1 h.time rfl rfl rfl rfl rfl rfl rfl

theorem waiverFields (h : Ready s base p left) :
    Matches (discounted s) (monthRow (price s) (net s)) (unused (discounted s)) :=
  common (discounted s) (price s) (net s) (kept h).2.2 h.time rfl rfl rfl rfl rfl rfl rfl

theorem reused (s : State) :
    (paid s).x 21 = s.stk 176 ∧
    (charged s).x 24 = s.stk 880 ∧ (charged s).x 25 = s.stk 368 ∧
    (discounted s).x 24 = s.stk 880 ∧ (discounted s).x 25 = s.stk 368 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms feeFields
#print axioms fullFields
#print axioms waiverFields
#print axioms reused
end NiuePay.A64.Deferred.Capture.Generator
