import LoanCallerBorrowSyntax
import LoanCallerBorrowSource

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def first16 {α : Type} : List α → Option (Bundle α)
  | x1::x2::x3::x4::x5::x6::x7::x8::x9::x10::x11::x12::x13::x14::x15::x16::_ => some ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16⟩
  | _ => none

theorem ordered {α : Type} {xs : List α} {b : Bundle α} (h : first16 xs = some b) :
    xs.take 16 = Identity.ordered b := by
  unfold first16 at h
  split at h
  · cases Option.some.inj h
    rfl
  · contradiction

abbrev Checks (e : Bundle Expected) (b : Bundle Bytes) :=
  Sequence.Certificates.replay Sequence.Certificates.aPos e.g1 b.g1 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.dPos e.g2 b.g2 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.firstLower e.g3 b.g3 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.firstUpper e.g4 b.g4 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.within e.g5 b.g5 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.nextLower e.g6 b.g6 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.nextUpper e.g7 b.g7 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.fan e.g8 b.g8 = some () ∧
  FieldSlice.Receipt.replay false Sequence.Certificates.kernel e.g9 b.g9 = some () ∧
  FieldSlice.Receipt.replay true Sequence.Certificates.kernel e.g10 b.g10 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.firstWrite e.g11 b.g11 = some () ∧
  Sequence.Certificates.replay (Sequence.Certificates.finalWrite 1) e.g12 b.g12 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.readBack e.g13 b.g13 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.initial e.g14 b.g14 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.empty e.g15 b.g15 = some () ∧
  Sequence.Certificates.replay Sequence.Certificates.same e.g16 b.g16 = some ()

theorem checks_iff {e : Bundle Expected} {b : Bundle Bytes} :
    Checks e b ↔ Sequence.Certificates.Issued 1 e b := by
  constructor
  · rintro ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16⟩
    exact ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16⟩
  · intro h
    exact ⟨h.one,h.two,h.three,h.four,h.five,h.six,h.seven,h.eight,h.nine,h.ten,h.eleven,h.twelve,h.thirteen,h.fourteen,h.fifteen,h.sixteen⟩

def inspect (label : String) (x : Stream) (doc tree : J) : Option Report := do
  let report ← Caller.inspect label x doc tree
  let p ← Schema.decode tree
  let parsed ← x.input.evidence.mapM EvidenceRead.read
  let expected ← first16 (parsed.map Cert.toExpected)
  let files ← first16 x.input.evidence
  if Exact p ∧ x.input.statements.take 16 = claims.map Claim.pair ∧ Checks expected files then
    some report
  else none

def read (label : String) (x : Stream) : Option Report := do
  let doc ← CoreVC.Native.Verify.parse 64 x.ofuda
  let tree ← CoreVC.Native.Verify.parse 256 x.input.core
  inspect label x doc tree

variable {label : String} {x : Stream} {doc tree : J} {report : Report}

theorem inspect_iff : inspect label x doc tree = some report ↔
    Caller.inspect label x doc tree = some report ∧
    ∃ p cs e b, Schema.decode tree = some p ∧
      x.input.evidence.mapM EvidenceRead.read = some cs ∧
      first16 (cs.map Cert.toExpected) = some e ∧ first16 x.input.evidence = some b ∧
      Exact p ∧ x.input.statements.take 16 = claims.map Claim.pair ∧
      Sequence.Certificates.Issued 1 e b := by
  simp only [inspect,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨r,h,p,a,cs,d,e,f,b,g,last⟩
    split at last
    next yes =>
      cases Option.some.inj last
      exact ⟨h,p,cs,e,b,a,d,f,g,yes.1,yes.2.1,checks_iff.mp yes.2.2⟩
    next => contradiction
  · rintro ⟨h,p,cs,e,b,a,d,f,g,yes,eq,ok⟩
    exact ⟨_,h,p,a,cs,d,e,f,b,g,if_pos ⟨yes,eq,checks_iff.mpr ok⟩⟩

theorem read_iff : read label x = some report ↔
    ∃ doc tree, CoreVC.Native.Verify.parse 64 x.ofuda = some doc ∧
      CoreVC.Native.Verify.parse 256 x.input.core = some tree ∧
      inspect label x doc tree = some report := by
  simp only [read,bind,Option.bind_eq_some_iff]
  exact ⟨fun ⟨d,e,t,f,g⟩ => ⟨d,t,e,f,g⟩,fun ⟨d,t,e,f,g⟩ => ⟨d,e,t,f,g⟩⟩

theorem refines (ok : read label x = some report) :
    Caller.read label x = some report := by
  obtain ⟨d,t,e,f,g⟩ := read_iff.mp ok
  exact Caller.read_iff.mpr ⟨d,t,e,f,(inspect_iff.mp g).1⟩

#print axioms checks_iff
#print axioms inspect_iff
#print axioms refines
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
