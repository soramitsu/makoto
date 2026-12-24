import CoreVCNativeIdentity

/-! Digest field consequences and known-answer checks, including the
56-byte two-block message. -/
namespace Makoto.S1.CoreVC.Native.Identity
open Bridge NativeProof Windows Verify Published CoreJson SHA256
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

variable {k : DirectAffineGoal.Kernel} {prelude : Octets} {x : Package}
  {d : Labels} {h : Index} {gs : List Goal}

theorem goal_at (ok : Bound prelude x d h gs) {i : Nat} {g : Goal} {r : Published.Row}
    (goal : gs[i]? = some g) (row : h.rows[i]? = some r) :
    g.id = r.id ∧ tagged "goal" (goalPayload d (String.join g.lines)) = some r.goal := by
  have eq := congrArg (fun rows => rows[i]?) ok.2.2.2.1
  simpa only [goalIdentity,List.getElem?_map,goal,row,Option.map_some,
    Option.some.injEq,Prod.mk.injEq] using eq

theorem wrong_core (read : CoreBytes.Projected (packBytes x.ofuda) Published.decode h)
    (bad : tagged "core" x.core ≠ some h.core) : check k prelude x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,_,_,_,_,seen,_,_,bound,_⟩ := sound ok
  cases seen.unique read
  exact bad bound.1

theorem wrong_file {file : String} {bs : Octets} (mem : (file,bs) ∈ x.files)
    (bad : (tagged "evidence" bs).map key ≠ some file) : check k prelude x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := sound ok
  obtain ⟨_,yes,eq,_⟩ := evidence bound mem
  exact bad (by simp [yes,eq])

theorem wrong_prelude {doc : J} (read : Verify.parse 256 x.ofuda = some doc)
    (refs : labels doc = some d) (bad : tagged "prelude" prelude ≠ some d.prelude) :
    check k prelude x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,_,_,parsed,fields,_,_,_,bound,_⟩ := sound ok
  cases Option.some.inj (parsed.symm.trans read)
  cases Option.some.inj (fields.symm.trans refs)
  exact bad bound.2.2.1

theorem empty_message : SHA256.digest [] = some
    [227,176,196,66,152,252,28,20,154,251,244,200,153,111,185,36,
      39,174,65,228,100,155,147,76,164,149,153,27,120,82,184,85] := by decide +kernel

theorem abc : SHA256.digest (utf8 "abc") = some
    [186,120,22,191,143,1,207,234,65,65,64,222,93,174,34,35,
      176,3,97,163,150,23,122,156,180,16,255,97,242,0,21,173] := by decide +kernel

theorem boundary : SHA256.digest (utf8
    "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") = some
    [36,141,106,97,210,6,56,184,229,192,38,147,12,62,96,57,
      163,60,228,89,100,255,33,103,246,236,237,212,25,219,6,193] := by decide +kernel

theorem escapes : quoteBytes "\"\\\n∀" = [34,92,34,92,92,92,110,226,136,128,34] ∧
    escape 0 = [92,117,48,48,48,48] ∧ escape 31 = [92,117,48,48,49,102] := by decide +kernel

#print axioms goal_at
#print axioms wrong_core
#print axioms wrong_file
#print axioms wrong_prelude
#print axioms empty_message
#print axioms abc
#print axioms boundary
#print axioms escapes
end Makoto.S1.CoreVC.Native.Identity
