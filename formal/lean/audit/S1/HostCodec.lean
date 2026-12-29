import HostCodecRules

/-! Derive both little-endian byte equations from the machine operations.
    All term checks use the decoded specifications and original hypotheses. -/
namespace Makoto.S1.HostReserve.VC.Package.Codec
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000

def leftByte : Rule :=
  ⟨[within (w 0) 65535,same (w 1) masked,same (b 2) (w 1),same (a 5) bytes],
    same (get (a 5) (.int 0)) (.get .MathInt (enc (w 0)) (.int 0)),by
    intro _ p ρ eqs s hs
    simp [Premises,within,same,masked,bytes] at hs
    obtain ⟨⟨lo,hi⟩,mask,byteEq,pairEq⟩ := hs
    simp [same,get,enc,Term.valApp,encoded eqs s,pairEq,byteEq,mask,low lo hi,nth]⟩

def rightByte : Rule :=
  ⟨[same (w 3) divided,same (b 4) (w 3),same (a 5) bytes],
    same (get (a 5) (.int 1)) (.get .MathInt (enc (w 0)) (.int 1)),by
    intro _ p ρ eqs s hs
    simp [Premises,same,divided,bytes,numeric] at hs
    obtain ⟨div,byteEq,pairEq⟩ := hs
    simp [same,get,enc,Term.valApp,encoded eqs s,pairEq,byteEq,div,nth]⟩

def joinBytes : Rule :=
  ⟨[same (ix 1) (.int 0),same (b 2) (get (a 0) (ix 1)),within (b 2) 255,
    same (w 3) (b 2),same (ix 4) (.int 1),same (b 5) (get (a 0) (ix 4)),
    within (b 5) 255,same (w 6) (b 5),same (w 7) (.bin .mul (w 6) (.int 256)),
    same (w 8) (.word .bor 16 false (w 3) (w 7))],
    same (w 8) (dec (get (a 0) (.int 0)) (get (a 0) (.int 1))),by
    intro _ p ρ eqs s hs
    simp [Premises,same,get,within,numeric] at hs
    obtain ⟨zero,x,⟨lx,hx⟩,lo,one,y,⟨ly,hy⟩,hi,shift,join⟩ := hs
    rw [zero,Image.numInt] at x
    rw [one,Image.numInt] at y
    simp only [same,get,dec,Term.holdsEq,Term.valVar,Term.valApp,Term.valCons,
      Term.valNil,Term.valGet,Term.valInt,Image.numInt,Image.childrenNode,decoded eqs s]
    rw [join,lo,shift,hi,Image.numInt,combine lx hx ly hy,x,y]⟩

abbrev chunk (i : Int) := Term.get .MathInt (enc (w 0)) (.int i)

def roundTrip : Rule :=
  ⟨[same (get (a 1) (.int 0)) (chunk 0),same (get (a 1) (.int 1)) (chunk 1),
    same (a 2) (a 1),same (a 3) (a 2),
    same (w 4) (dec (get (a 3) (.int 0)) (get (a 3) (.int 1))),
    same (w 5) (w 4),same (w 6) (w 5),same (dec (chunk 0) (chunk 1)) (w 0)],
    same (w 6) (w 0),by
    intro _ p ρ _ _ hs
    simp [Premises,same,get,dec,Term.valApp] at hs
    obtain ⟨first,last,x,y,z,u,r,law⟩ := hs
    simp only [same,Term.holdsEq,Term.valVar]
    rw [r,u,z,y,x,first,last,law]⟩

def rules : List Rule := [
  widen (w 2) 65535 18446744073709551615 (by decide),
  widen (b 8) 255 18446744073709551615 (by decide),
  widen (b 11) 255 18446744073709551615 (by decide),
  widen (b 2) 255 65535 (by decide),widen (b 5) 255 65535 (by decide),
  atPair (a 6) 0 (by decide) (by decide) false,atPair (a 6) 1 (by decide) (by decide) false,
  atPair (a 1) 0 (by decide) (by decide) true,atPair (a 1) 1 (by decide) (by decide) true,
  atPair (a 0) 0 (by decide) (by decide) true,atPair (a 0) 1 (by decide) (by decide) true,
  atPair (a 0) 0 (by decide) (by decide) false,atPair (a 0) 1 (by decide) (by decide) false,
  inEncoding 0 (by decide) (by decide),inEncoding 1 (by decide) (by decide),
  fitsMask,fitsDiv,fitsMul,leftByte,rightByte,joinBytes,roundTrip,
  ⟨[],.bin .lt (.int 8) (.int 16),by intros; exact (by decide : (8 : Int) < 16)⟩,
  ⟨[within (w 0) 65535],.bin .and (.bin .le (.int 0) (w 0)) (.bin .lt (w 0) (.int 65536)),by
    intro _ p ρ _ _ hs
    simp [Premises,within] at hs ⊢
    omega⟩]

def accepts (p : Schema.Program) (g : Obligation) :=
  Mask.accepts p g || (Law.lookup p 0 [0] Law.encodes && Law.lookup p 1 [0,1] Law.decodes &&
    rules.any (matchesGoal g))

theorem valid [m : Meaning] {p : Schema.Program} {g : Obligation} (eqs : Follows p m)
    (ok : accepts p g = true) : g.Valid p := by
  simp only [accepts,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at ok
  rcases ok with mask | ⟨⟨enc,dec⟩,r,_,hit⟩
  · exact Mask.valid eqs mask
  · exact useRule eqs ⟨enc,dec⟩ hit

def rule : Derived.Rule := ⟨accepts,fun eqs ok => valid eqs ok⟩
def verify (bytes : List UInt8) := Derived.verify rule id bytes

theorem fromBytes {bytes : List UInt8} {p : Schema.Program} (ok : verify bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → ∀ next, @AllGoals m p next ∧ @Correct m p next :=
  Derived.fromBytes ok

end Makoto.S1.HostReserve.VC.Package.Codec
