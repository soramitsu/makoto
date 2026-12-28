theorem releaseFixedBounds (at_ end_ len j : Nat) (bound : len < 2^64)
    (readable : end_ ≤ len ∧ at_ ≤ end_ ∧ 8 ≤ end_ - at_) (offset : j < 8) :
    at_ + j < len ∧ at_ + 8 ≤ end_ ∧ at_+8 < 2^64 := by omega

-- x11 starts at ~at, decreases on each continuation and is negated on return.
-- x12 is the remaining input count. Its zero test prevents another load.
theorem releaseCounter (at_ i end_ len : Nat) (hi : at_+i < end_)
    (bounded : end_ ≤ len ∧ len < 2^64) :
    (2^64 - (2^64-1-at_-i) = at_+i+1) ∧
    (end_-at_-i-1 ≠ 0 ↔ at_+(i+1) < end_) ∧
    2^64-1-at_-i > 0 ∧ end_-at_-i > 0 ∧ at_+i+1 < 2^64 := by omega
