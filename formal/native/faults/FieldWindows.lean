import Decisions

/-! Checked Darwin ARM64 finish_field. Each rule covers one contiguous group of instructions.
    Branch rules decode their signed displacement. A native call may clobber all caller-saved
    registers; the only values used after environment calls are X20 (extra) and X21 (saved child end).
    The slice descriptor and normal Darwin call/return ABI are assumed live. -/
namespace Norito.Native.Diagnostics.FieldWindows
open Norito.Native.Diagnostics

structure Targets where
  base : Nat
  putPrefix : Nat
  memcpy : Nat
  memmove : Nat

inductive Inst
  | raw (value : Nat)
  | cond (cc target : Nat)
  | cb (opcode target : Nat)
  | b (target : Nat)
  | bl (target : Nat)

instance : OfNat Inst n := ⟨.raw n⟩

def matchesWord (base pc w : Nat) : Inst → Bool
  | .raw value => w == value
  | .cond cc q => w &&& 0xff00001f == 0x54000000 + cc &&
      relative pc (bits w 5 19) 19 1 == some q
  | .cb opcode q => w &&& 0xff00001f == opcode && relative pc (bits w 5 19) 19 1 == some q
  | .b q => w >>> 26 == 5 && relative pc (bits w 0 26) 26 1 == some q
  | .bl q => w >>> 26 == 37 && relative (base+4*pc) (bits w 0 26) 26 4 == some q

abbrev Code := List Inst

/-- Every word of the ordinary function body, with local targets in word offsets from entry.
    The last 50 words are the separately decoded stderr/exit blocks. -/
def rules (t : Targets) : List (Nat × Code) := [
  -- Frame, X19 := slice length, X11 := fixed ? 8 : 1, X12 := len - child (SUBS).
  (0,[0xd10183ff,0xa90167fa,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,
      0xf9400413,0xf2407c6d,0x52800109,0x9a9f052b,0xeb02026c,.cond 2 24]),
  (13,[0xd2800009,0xd280000a]),
  (15,[0xaa0903e0,0xaa0a03e1,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0xa94167fa,0x910183ff,0xd65f03c0]),
  -- X8 := child, X14 := child - at (SUBS), compare X11 with X14.
  (24,[0xaa0203e8,0xd2800009,0xd280000a,0xeb01004e,.cond 3 15,0xeb0e017f,.cond 8 15]),
  (31,[0xab01016a,.cond 2 135]), -- ADDS X10,X11,X1; B.HS
  (33,[0xeb0a0103,.cond 3 145]), -- SUBS X3,X8,X10; B.LO
  (35,[0xf10001bf,0x1a9f07e2,.cb 0xb400000d 50,0x5280002d,0xf102007f,.cond 3 46,0xaa0303e9]),
  (42,[0xd34efd2e,0xd347fd29,0x910005ad,.cb 0xb500000e 42]), -- shifts by 14 and 7, width++
  (46,[0xcb0b01b4,0xeb0c029f,.cond 8 13,.b 54]), -- X20 := width - reserved; CMP X20,X12
  (50,[0x5280010d,0xcb0b01b4,0xeb0c029f,.cond 8 13]),
  (54,[0xf9400016,0xeb0b01bf,0xaa0803f5,.cond 0 84,0xeb0a011f,.cond 9 84]), -- X21 := X8
  -- Address alias tests. All three copy routes preserve X10/X20/X21 up to the copy.
  (60,[0xeb140269,.cond 3 73,0xeb09011f,.cond 8 73,0x8b0a02c9,0x8b140120,
       0xcb0d016b,0xeb09001f,0x9a8b828b,0xeb03017f,.cond 2 93,0xeb09001f,.cond 2 100]),
  (73,[0xd1000508,0x8b1402c9]), -- decrement X8 and compute destination base
  (75,[0xab08028b,.cond 2 115]), -- X11 := X20 + X8 (ADDS)
  (77,[0xeb13017f,.cond 2 125]), -- CMP X11,X19
  (79,[0x38686acb,0x3828692b,0xeb0a011f,0xd1000508,.cond 8 75]), -- CMP before non-flag SUB
  (84,[0xa9004ff6,0x910003e0,.bl t.putPrefix,0xf2401c1f,.cond 0 13]),
  (89,[0xab15028a,.cond 2 155,0x52800029,.b 15]), -- ADDS X10,X20,X21
  (93,[0xaa0103f7,0xaa0903e1,0xaa0203f8,0xaa0303e2,0xaa0303f9,.bl t.memcpy,.b 106]),
  (100,[0xaa0103f7,0xaa0903e1,0xaa0203f8,0xaa0303e2,0xaa0303f9,.bl t.memmove]),
  (106,[0xaa1803e2,0xaa1903e3,0xaa1703e1,0xa9004ff6,0x910003e0,.bl t.putPrefix,
        0xf2401c1f,.cond 1 89,.b 13])]

def matchRule (raw : Array Nat) (base : Nat) (r : Nat × Code) : Bool :=
  r.2.zipIdx.all fun (inst,i) => (raw[r.1+i]?).any (fun w => matchesWord base (r.1+i) w inst)

def certificate (raw : Array Nat) (t : Targets) : Bool :=
  raw.size == 115 && (rules t).all (matchRule raw t.base)

abbrev modulus : Nat := 2^64
def sub64 (x y : Nat) := (x+modulus-y)%modulus

structure Args where
  cursor : Word -- entry X1
  child : Word  -- entry X2
  extent : Word -- [entry X0 + 8]
  layout : BitVec 32 -- W3

/-- Live GPRs carried from group to group: room is X12, reserve is X11, start is X10,
    extra is X20, saved is X21 and index is X8. At the reverse bounds check dst is X11.
    The entry child remains in X8 through dispatch; after dispatch the two are independent. -/
inductive At
  | entry | reject | returned
  | order (room reserve : Nat)
  | addStart (room reserve : Nat)
  | childSize (room reserve start : Nat)
  | chooseWidth (room reserve start size : Nat)
  | widthLoop (room reserve start size count rest : Nat)
  | room (fixed : Bool) (room reserve start width : Nat)
  | dispatch (reserve start width extra : Nat)
  | alias (start extra saved : Nat)
  | reverseInit (start extra saved : Nat)
  | reverseAdd (start extra saved index : Nat)
  | reverseBound (start extra saved index dst : Nat)
  | reverseCopy (start extra saved index : Nat)
  | put (extra saved : Nat)
  | finish (extra saved : Nat)
  | libc (move : Bool) (extra saved : Nat)
  | afterLibc (extra saved : Nat)
  | fault (site : Nat)
  deriving DecidableEq

def pc : At → Nat
  | .entry => 0 | .reject => 13 | .returned => 15 | .order .. => 24 | .addStart .. => 31
  | .childSize .. => 33 | .chooseWidth .. => 35 | .widthLoop .. => 42
  | .room fixed .. => if fixed then 50 else 46
  | .dispatch .. => 54 | .alias .. => 60 | .reverseInit .. => 73 | .reverseAdd .. => 75
  | .reverseBound .. => 77 | .reverseCopy .. => 79 | .put .. => 84 | .finish .. => 89
  | .libc move .. => if move then 100 else 93 | .afterLibc .. => 106 | .fault offset => offset

/-- The instruction-group transition. The alias-path choice overapproximates the raw pointer
    comparisons; all three targets are checked and none clobbers the saved end or extra.
    Calls may return either prefix success or failure; a terminating callee has no next step. -/
def transfer (a : Args) (environment : Nat) : At → Option At
  | .entry =>
    if a.child.toNat ≤ a.extent.toNat then
      some (.order (a.extent.toNat-a.child.toNat) (if a.layout == 0 then 8 else 1)) else some .reject
  | .reject => some .returned
  | .returned | .fault _ => none
  | .order room r =>
    if a.child.toNat < a.cursor.toNat || a.child.toNat-a.cursor.toNat < r then some .returned
    else some (.addStart room r)
  | .addStart room r =>
    let sum := r+a.cursor.toNat
    if modulus ≤ sum then some (.fault 135) else some (.childSize room r (sum%modulus))
  | .childSize room r start =>
    if a.child.toNat < start then some (.fault 145)
    else some (.chooseWidth room r start (a.child.toNat-start))
  | .chooseWidth room r start size =>
    if a.layout == 0 then some (.room true room r start 8)
    else if size < 128 then some (.room false room r start 1)
    else some (.widthLoop room r start size 1 size)
  | .widthLoop room r start size count rest =>
    let next := (count+1)%modulus
    if rest / 16384 != 0 then some (.widthLoop room r start size next (rest/128))
    else some (.room false room r start next)
  | .room _ room r start width =>
    let extra := sub64 width r
    if room < extra then some .reject else some (.dispatch r start width extra)
  | .dispatch r start width extra =>
    if width == r || a.child.toNat ≤ start then some (.put extra a.child.toNat)
    else some (.alias start extra a.child.toNat)
  | .alias start extra saved =>
    if environment == 0 then some (.reverseInit start extra saved)
    else some (.libc (environment != 1) extra saved)
  | .reverseInit start extra saved => some (.reverseAdd start extra saved (sub64 a.child.toNat 1))
  | .reverseAdd start extra saved i =>
    let sum := extra+i
    if modulus ≤ sum then some (.fault 115) else some (.reverseBound start extra saved i (sum%modulus))
  | .reverseBound start extra saved i dst =>
    if a.extent.toNat ≤ dst then some (.fault 125) else some (.reverseCopy start extra saved i)
  | .reverseCopy start extra saved i =>
    if start < i then some (.reverseAdd start extra saved (sub64 i 1)) else some (.put extra saved)
  | .put extra saved | .afterLibc extra saved =>
    if environment%256 == 0 then some .reject else some (.finish extra saved)
  | .finish extra saved =>
    if modulus ≤ extra+saved then some (.fault 155) else some .returned
  | .libc _ extra saved => some (.afterLibc extra saved)

/-- An undecoded group is never treated as an ordinary returning step. -/
def execute (raw : Array Nat) (t : Targets) (a : Args) (environment : Nat) (s : At) : Option At :=
  if (rules t).any (fun r => r.1 == pc s && matchRule raw t.base r) then transfer a environment s else none

inductive Run (raw : Array Nat) (t : Targets) (a : Args) : At → Prop where
  | entry : Run raw t a .entry
  | step : Run raw t a s → execute raw t a environment s = some z → Run raw t a z

def Invariant (a : Args) : At → Prop
  | .entry | .reject | .returned => True
  | .order room _ => room+a.child.toNat = a.extent.toNat
  | .addStart room r => room+a.child.toNat = a.extent.toNat ∧ r+a.cursor.toNat ≤ a.child.toNat
  | .childSize room _ start | .chooseWidth room _ start _ | .widthLoop room _ start _ _ _
  | .room _ room _ start _ => room+a.child.toNat = a.extent.toNat ∧ start ≤ a.child.toNat
  | .dispatch _ start _ extra => extra+a.child.toNat ≤ a.extent.toNat ∧ start ≤ a.child.toNat
  | .alias start extra saved | .reverseInit start extra saved =>
    extra+saved ≤ a.extent.toNat ∧ saved = a.child.toNat ∧ start < saved
  | .reverseAdd start extra saved i | .reverseCopy start extra saved i =>
    extra+saved ≤ a.extent.toNat ∧ saved = a.child.toNat ∧ start ≤ i ∧ i < saved
  | .reverseBound start extra saved i dst =>
    extra+saved ≤ a.extent.toNat ∧ saved = a.child.toNat ∧ start ≤ i ∧ i < saved ∧ dst = extra+i
  | .put extra saved | .finish extra saved | .libc _ extra saved | .afterLibc extra saved =>
    extra+saved ≤ a.extent.toNat
  | .fault _ => False

private theorem dec64 {n : Nat} (positive : 0 < n) (bound : n < modulus) : sub64 n 1 = n-1 := by
  unfold sub64
  have eq : n+modulus-1 = (n-1)+modulus := by omega
  rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem preserved {a s z environment} (inv : Invariant a s) (step : transfer a environment s = some z) :
    Invariant a z := by
  have bound := a.extent.isLt
  change a.extent.toNat < modulus at bound
  cases s <;> simp only [transfer] at step
  all_goals repeat' split at step
  all_goals try contradiction
  all_goals simp only [Option.some.injEq] at step
  all_goals first | contradiction | subst z
  all_goals simp only [Invariant] at *
  all_goals try simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at *
  all_goals try simp (disch := omega) only [Nat.mod_eq_of_lt]
  all_goals try rw [dec64 (by omega) (by omega)]
  all_goals repeat' constructor
  all_goals first | trivial | omega

/-- Completeness for the signed function: every represented ordinary PC has a checked rule.
    Only fault states (the terminal fwrite/exit bodies) lack an ordinary rule. -/
theorem complete {raw t} (cert : certificate raw t = true) (s : At)
    (ordinary : ∀ n, s ≠ .fault n) :
    execute raw t a environment s = transfer a environment s := by
  have checked := (Bool.and_eq_true_iff.mp cert).2
  have all := List.all_eq_true.mp checked
  unfold execute
  suffices (rules t).any (fun r => r.1 == pc s && matchRule raw t.base r) = true by simp [this]
  apply List.any_eq_true.mpr
  suffices ∃ r ∈ rules t, r.1 = pc s by
    obtain ⟨r,mem,eq⟩ := this
    exact ⟨r,mem,by simp [eq,all r mem]⟩
  cases s <;> simp only [pc]
  all_goals first | exact False.elim (ordinary _ rfl) | (split <;> simp [rules]) | simp [rules]

theorem fromEntry {raw t a s} (cert : certificate raw t = true) (run : Run raw t a s) :
    ∀ n, s ≠ .fault n := by
  have inv : Invariant a s := by
    induction run with
    | entry => trivial
    | @step s environment z _ step ih =>
      have ordinary : ∀ n, s ≠ .fault n := by rintro n rfl; exact ih
      rw [complete cert s ordinary] at step
      exact preserved ih step
  rintro n rfl
  exact inv

end Norito.Native.Diagnostics.FieldWindows
