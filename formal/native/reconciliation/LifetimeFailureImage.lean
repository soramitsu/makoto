import LifetimeImage

/-!
Words 149 through 159 of the reservation routine. On failure the
routine stores the two error words from Q0 before publishing the
all-ones sentinel. It passes the partial headers to the same destructor
and uses the common return sequence, also reached after a successful
header copy. This slice starts with the error payload already in Q0.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option format.width 200

def scratch : Nat := 0x100007258
def start : Nat := scratch + 4*149

def words : List Nat := [
  0x3c808000,0x92800008,0xf9000008,0x910023e0,0x97ffe8d4,
  0xa9517bfd,0xa9504ff4,0xa94f57f6,0xa94e6ffc,0x910483ff,0xd65f03c0]

private def addSP (d n : Nat) := 0x91000000 + 1024*n + 32*31 + d
private def loadPair (a b n : Nat) := 0xa9400000 + 32768*(n/8) + 1024*b + 32*31 + a

def setup : List Nat := [
  0x3c800000 + 4096*8,  -- STUR Q0, [X0,#8]
  0x92800000 + 8,       -- MOVN X8, #0
  0xf9000000 + 8,       -- STR X8, [X0]
  addSP 0 8]

def restore : List Nat := [
  loadPair 29 30 272, loadPair 20 19 256, loadPair 22 21 240, loadPair 28 27 224,
  addSP 31 288, 0xd65f0000 + 32*30]

private def call := 0x94000000 + (2^26 + Image.base/4 - (start/4 + 4))

theorem matched : start = 0x1000074ac ∧ words = setup ++ [call] ++ restore ∧
    words.length = 11 := by decide +kernel

theorem frames : words.take 4 = setup ∧ words.drop 5 = restore := by decide +kernel

def dispatch (slide : Word) :=
  words[4]?.bind fun w => AdapterCall.bl w (slide + BitVec.ofNat 64 (start+4*4))

theorem linked (slide : Word) :
    dispatch slide = some (slide + 0x10000180c,slide + 0x1000074c0) := by
  have dest : AdapterCall.bl 0x97ffe8d4 (BitVec.ofNat 64 (start+4*4)) =
      some (0x10000180c,0x1000074c0) := by decide +kernel
  exact AdapterCall.relocate dest slide

#print axioms matched
#print axioms frames
#print axioms linked
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
