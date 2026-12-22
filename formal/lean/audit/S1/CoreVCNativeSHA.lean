import Std

/-! SHA-256 for the bounded byte strings used by release replay. Bit
operations on natural numbers use explicit 32-bit truncation. The
compression state has eight words. Message length is encoded as a
64-bit big-endian bit count. -/
namespace Makoto.S1.CoreVC.Native.SHA256
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

abbrev Octets := List UInt8

structure State where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  deriving DecidableEq, Repr

-- FIPS 180-4, sections 4.2.2 and 5.3.3.
def initial : State :=
  ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩

private def constants : List Nat := [
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def word (x : Nat) := x % 0x100000000
private def rotr (x k : Nat) := (x >>> k) ||| word (x <<< (32-k))
private def lower0 (x : Nat) := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
private def lower1 (x : Nat) := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
private def upper0 (x : Nat) := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
private def upper1 (x : Nat) := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

private def readWord (xs : Array UInt8) (i : Nat) : Nat :=
  let byte := fun j => (xs.getD (i+j) 0).toNat
  (byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3

-- A 16-word sliding window. Each step emits w[t] and computes w[t+16].
private structure Window where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  w8 : Nat
  w9 : Nat
  w10 : Nat
  w11 : Nat
  w12 : Nat
  w13 : Nat
  w14 : Nat
  w15 : Nat

private def slide (s : Window) : Window :=
  ⟨s.w1,s.w2,s.w3,s.w4,s.w5,s.w6,s.w7,s.w8,
    s.w9,s.w10,s.w11,s.w12,s.w13,s.w14,s.w15,
    word (lower1 s.w14 + s.w9 + lower0 s.w1 + s.w0)⟩

private def window (xs : Array UInt8) : Window :=
  let w := readWord xs
  ⟨w 0,w 4,w 8,w 12,w 16,w 20,w 24,w 28,
    w 32,w 36,w 40,w 44,w 48,w 52,w 56,w 60⟩

private def step (s : State) (kw : Nat × Nat) : State :=
  let ch := (s.e &&& s.f) ^^^ ((s.e ^^^ 0xffffffff) &&& s.g)
  let maj := (s.a &&& s.b) ^^^ (s.b &&& s.c) ^^^ (s.c &&& s.a)
  let t1 := s.h + upper1 s.e + ch + kw.1 + kw.2
  let t2 := upper0 s.a + maj
  ⟨word (t1+t2),s.a,s.b,s.c,word (s.d+t1),s.e,s.f,s.g⟩

private def compress (s : State) (block : Octets) : State :=
  let t := (constants.foldl (fun (sw : State × Window) k =>
    (step sw.1 (k,sw.2.w0),slide sw.2)) (s,window block.toArray)).1
  ⟨word (s.a+t.a),word (s.b+t.b),word (s.c+t.c),word (s.d+t.d),
    word (s.e+t.e),word (s.f+t.f),word (s.g+t.g),word (s.h+t.h)⟩

private def bigEndian (width x : Nat) : Octets :=
  (List.range width).reverse.map fun i => (x >>> (8*i)).toUInt8

def pad (msg : Octets) : Octets :=
  let zeros := (119 - msg.length % 64) % 64
  msg ++ 128 :: (List.replicate zeros 0 ++ bigEndian 8 (8*msg.length))

private def run : Nat → State → Octets → State
  | 0, s, _ => s
  | n+1, s, xs => run n (compress s (xs.take 64)) (xs.drop 64)

def chain (s : State) (xs : Octets) := run (xs.length/64) s xs

def output (t : State) : Octets :=
  [t.a,t.b,t.c,t.d,t.e,t.f,t.g,t.h].flatMap (bigEndian 4)

def digest (msg : Octets) : Option Octets :=
  if msg.length ≥ 2^61 then none
  else some (output (chain initial (pad msg)))

def frame (domain : String) (payload : Octets) : Octets :=
  ("makoto." ++ domain ++ ".v1").toUTF8.data.toList ++ 0 :: payload

def tagged (domain : String) (payload : Octets) := digest (frame domain payload)

theorem padded (xs : Octets) :
    (pad xs).length % 64 = 0 ∧ xs.length + 9 ≤ (pad xs).length ∧
    (pad xs).length ≤ xs.length + 72 := by
  simp only [pad,bigEndian,List.length_append,List.length_cons,List.length_replicate,
    List.length_map,List.length_reverse,List.length_range]
  omega

theorem size {xs ys : Octets} (ok : digest xs = some ys) :
    xs.length < 2^61 ∧ ys.length = 32 := by
  unfold digest at ok
  split at ok
  · contradiction
  · cases ok
    exact ⟨by omega,by simp [output,bigEndian]⟩

private theorem run_append {m : Nat} {front : Octets} (n : Nat) (s : State) (back : Octets)
    (len : front.length = 64*m) :
    run (m+n) s (front ++ back) = run n (run m s front) back := by
  induction m generalizing front s with
  | zero =>
    simp at len
    simp [len,run]
  | succ m ih =>
    have enough : 64 ≤ front.length := by omega
    rw [Nat.succ_add,run,run,List.take_append_of_le_length enough,
      List.drop_append_of_le_length enough]
    apply ih
    rw [List.length_drop]
    omega

/-- Split a long computation at a whole block. Both the intermediate
state and the continuation are checked independently. -/
theorem split {xs expected : Octets} {n : Nat} {mid : State}
    (fit : xs.length < 2^61) (enough : 64*n ≤ (pad xs).length)
    (first : chain initial ((pad xs).take (64*n)) = mid)
    (last : output (chain mid ((pad xs).drop (64*n))) = expected) :
    digest xs = some expected := by
  have len : ((pad xs).take (64*n)).length = 64*n := by
    rw [List.length_take,Nat.min_eq_left enough]
  have whole : ∀ a b : Octets, a.length = 64*n →
      chain initial (a ++ b) = chain (chain initial a) b := by
    intro a b size
    unfold chain
    rw [List.length_append,size,Nat.mul_add_div (by decide),Nat.mul_div_cancel_left _ (by decide)]
    exact run_append _ _ _ size
  rw [digest,if_neg (Nat.not_le.mpr fit)]
  have joined := whole _ ((pad xs).drop (64*n)) len
  rw [List.take_append_drop,first] at joined
  rw [joined,last]

#print axioms split
#print axioms padded
#print axioms size
end Makoto.S1.CoreVC.Native.SHA256
