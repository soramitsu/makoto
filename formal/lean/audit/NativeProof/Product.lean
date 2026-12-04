import audit.NativeProof.Addition

namespace NativeProof.Product
open CoreExec
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Extract precisely the two pieces of a completed child call that the
parent observes: its return value and its mutable register. -/
theorem returned (p : Nat → Option Fn) (n id : Nat) (args : List Val) (v arr : Val)
    (ok : observe p n id args (some 0) = some (v, some arr)) :
    ∃ f initial out, p id = some f ∧ bind f args = some initial ∧
      run p n initial f.body = some (v,out) ∧ out[0]? = some arr := by
  cases fn : p id with
  | none => simp [observe, fn] at ok
  | some f =>
    cases ini : bind f args with
    | none => simp [observe, fn, ini] at ok
    | some initial =>
      cases outcome : run p n initial f.body with
      | none => simp [observe, fn, ini, outcome] at ok
      | some res =>
        obtain ⟨answer, out⟩ := res
        cases slot : out[0]? with
        | none => simp [observe, fn, ini, outcome, Option.mapM, slot] at ok
        | some a =>
          obtain ⟨rfl, rfl⟩ : answer = v ∧ a = arr := by
            simpa [observe, fn, ini, outcome, Option.mapM, slot] using ok
          exact ⟨f,initial,out,rfl,ini,outcome,slot⟩

/-- Any nested add_at observation can be used at its actual mutable-call
instruction, with the modified register and return value restored in order. -/
theorem invokeAt (p : Nat → Option Fn) (fuel id dst reg : Nat) (fr : Frame) (a b : Operand)
    (before av bv answer after : Val) (tail : List Stmt) (fitsReg : reg < fr.size) (fits : dst < fr.size)
    (h0 : operand fr (.copy reg) = some before)
    (ha : operand fr a = some av) (hb : operand fr b = some bv)
    (call : observe p fuel id [before,av,bv] (some 0) = some (answer,some after)) :
    run p (fuel+1) fr (.call dst id [.mutable reg,.value a,.value b] :: tail) =
      run p fuel ((fr.setIfInBounds reg after).setIfInBounds dst answer) tail := by
  obtain ⟨f, initial, out, fn, ini, body, mutable⟩ := returned _ _ _ _ _ _ call
  simp [run, fn, arg, h0, ha, hb, ini, body, restore, List.zipIdx,
    mutable, setLocal, fitsReg, fits, guard]

theorem invokeThree (p : Nat → Option Fn) (fuel id dst reg : Nat) (fr : Frame) (a b c : Operand)
    (before av bv cv answer after : Val) (tail : List Stmt) (fitsReg : reg < fr.size) (fits : dst < fr.size)
    (h0 : operand fr (.copy reg) = some before)
    (ha : operand fr a = some av) (hb : operand fr b = some bv) (hc : operand fr c = some cv)
    (call : observe p fuel id [before,av,bv,cv] (some 0) = some (answer,some after)) :
    run p (fuel+1) fr (.call dst id [.mutable reg,.value a,.value b,.value c] :: tail) =
      run p fuel ((fr.setIfInBounds reg after).setIfInBounds dst answer) tail := by
  obtain ⟨f, initial, out, fn, ini, body, mutable⟩ := returned _ _ _ _ _ _ call
  simp [run, fn, arg, h0, ha, hb, hc, ini, body, restore, List.zipIdx,
    mutable, setLocal, fitsReg, fits, guard]

theorem invokeRead (p : Nat → Option Fn) (fuel id dst a b : Nat) (fr : Frame)
    (av bv answer : Val) (tail : List Stmt) (fits : dst < fr.size)
    (ha : operand fr (.copy a) = some av) (hb : operand fr (.copy b) = some bv)
    (call : observe p fuel id [av,bv] none = some (answer,none)) :
    run p (fuel+1) fr (.call dst id [.shared a,.shared b] :: tail) =
      run p fuel (fr.setIfInBounds dst answer) tail := by
  cases fn : p id with
  | none => simp [observe, fn] at call
  | some f =>
    cases ini : bind f [av,bv] with
    | none => simp [observe, fn, ini] at call
    | some initial =>
      cases outcome : run p fuel initial f.body with
      | none => simp [observe, fn, ini, outcome] at call
      | some res =>
        obtain ⟨v,out⟩ := res
        have eq : v = answer := by simpa [observe, fn, ini, outcome, Option.mapM] using call
        subst v
        simp [run, fn, arg, ha, hb, ini, outcome, restore, List.zipIdx, setLocal, fits, guard]

def afterHigh : List Stmt :=
  [.letv 8 (.use (.copy 7)),
   .branch (.copy 6) [.letv 9 (.use (.copy 8))] [.letv 9 (.use (.const (.flag false)))], .ret (.copy 9)]
def highCall (aid : Nat) := Stmt.call 7 aid [.mutable 0,.value (.const (.word 2)),.value (.copy 2)]
def afterLow (aid : Nat) := .letv 6 (.use (.copy 5)) :: highCall aid :: afterHigh
def lowCall (aid : Nat) := Stmt.call 5 aid [.mutable 0,.value (.const (.word 0)),.value (.copy 1)]
def fast (aid : Nat) := lowCall aid :: afterLow aid

def slowBegin : List Stmt :=
  [(.letv 10 (.binary .mask (.copy 1) (.const (.word 4294967295)))),
   (.letv 11 (.binary .shr (.copy 1) (.const (.word 32)))),
   (.letv 12 (.binary .mask (.copy 2) (.const (.word 4294967295)))),
   (.letv 13 (.binary .shr (.copy 2) (.const (.word 32)))),
   (.letv 14 (.array [(.copy 10),
   (.copy 11),
   (.copy 12),
   (.copy 13)])),
   (.letv 15 (.binary .mask (.copy 3) (.const (.word 4294967295)))),
   (.letv 16 (.binary .shr (.copy 3) (.const (.word 32)))),
   (.letv 17 (.use (.const (.word 0))))]
def slowHead : List Stmt :=
  [(.letv 18 (.binary .lt (.copy 17) (.const (.word 4))))]
def stepIndex : List Stmt :=
  [.letv 36 (.load ⟨17,none⟩), .letv 37 (.binary .add (.copy 36) (.const (.word 1))),
   .assign ⟨17,none⟩ (.copy 37)]
def failure (slot : Nat) : Stmt := .branch (.copy slot) [.ret (.const (.flag false))] []
def afterUpper : List Stmt := [.letv 34 (.use (.copy 33)), .letv 35 (.neg (.copy 34)), failure 35]
def upperCall (aid : Nat) : Stmt := .call 33 aid [.mutable 0,.value (.copy 29),.value (.copy 32)]
def upper (aid : Nat) : List Stmt :=
  [.letv 29 (.binary .add (.copy 17) (.const (.word 1))), .bounds 30 (.copy 17) ⟨14,none⟩,
   .letv 31 (.load ⟨14,some 30⟩), .letv 32 (.binary .mul (.copy 31) (.copy 16)), upperCall aid] ++ afterUpper
def upperChoice (aid : Nat) : Stmt := .branch (.copy 28) (upper aid) []
def afterLower (aid : Nat) : List Stmt :=
  [.letv 26 (.use (.copy 25)), .letv 27 (.neg (.copy 26)), failure 27,
   .letv 28 (.binary .ne (.copy 16) (.const (.word 0))), upperChoice aid]
def lowerCall (aid : Nat) : Stmt := .call 25 aid [.mutable 0,.value (.copy 17),.value (.copy 24)]
def lower (aid : Nat) : List Stmt :=
  [.bounds 22 (.copy 17) ⟨14,none⟩, .letv 23 (.load ⟨14,some 22⟩),
   .letv 24 (.binary .mul (.copy 23) (.copy 15)), lowerCall aid] ++ afterLower aid
def lowerChoice (aid : Nat) : Stmt := .branch (.copy 21) (lower aid) []
def slowBody (aid : Nat) : List Stmt :=
  [.bounds 19 (.copy 17) ⟨14,none⟩, .letv 20 (.load ⟨14,some 19⟩),
   .letv 21 (.binary .ne (.copy 20) (.const (.word 0))), lowerChoice aid] ++ stepIndex
def loopTail (aid : Nat) : List Stmt := [.loop slowHead (.copy 18) (slowBody aid), .ret (.const (.flag true))]
def slow (aid : Nat) : List Stmt := slowBegin ++ loopTail aid
def compiled (aid : Nat) : Fn :=
  ⟨38, .letv 4 (.binary .eq (.copy 3) (.const (.word 1))) ::
    .branch (.copy 4) (fast aid) [] :: slow aid⟩

private def state (ds : List Nat) (lo hi : Nat) (r5 r6 r7 r8 : Val) : Frame :=
  #[.words ds, .word lo, .word hi, .word 1, .flag true, r5, r6, r7, r8, .unset] ++ Array.replicate 28 .unset

private theorem intro_fast (p : Nat → Option Fn) (id aid fuel : Nat) (matchFn : p id = some (compiled aid))
    (ds : List Nat) (lo hi : Nat) :
    observe p (fuel+2) id [.words ds, .word lo, .word hi, .word 1] (some 0) =
      Addition.result p fuel (state ds lo hi .unset .unset .unset .unset) (fast aid ++ slow aid) := by
  simp only [observe, matchFn]
  cbv

private theorem call_low (p : Nat → Option Fn) (aid fuel lo hi : Nat) (ds out : List Nat) (ok : Bool)
    (child : observe p (fuel+1) aid [.words ds,.word 0,.word lo] (some 0) =
        some (.flag ok,some (.words out))) :
    Addition.result p (fuel+2) (state ds lo hi .unset .unset .unset .unset) (fast aid ++ slow aid) =
    Addition.result p fuel (state out lo hi (.flag ok) (.flag ok) .unset .unset)
      (highCall aid :: (afterHigh ++ slow aid)) := by
  unfold Addition.result
  rw [show fast aid ++ slow aid = lowCall aid :: (afterLow aid ++ slow aid) by rfl]
  unfold lowCall
  rw [invokeAt p (fuel+1) aid 5 0 _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cbv

private theorem call_high (p : Nat → Option Fn) (aid fuel lo hi : Nat) (ds out : List Nat)
    (lowOK highOK : Bool) (child : observe p (fuel+5) aid [.words ds,.word 2,.word hi] (some 0) =
      some (.flag highOK,some (.words out))) :
    Addition.result p (fuel+6) (state ds lo hi (.flag lowOK) (.flag lowOK) .unset .unset)
      (highCall aid :: (afterHigh ++ slow aid)) =
    some (.flag (lowOK && highOK),some (.words out)) := by
  unfold Addition.result highCall
  rw [invokeAt p (fuel+5) aid 7 0 _ _ _ _ _ _ _ _ _ (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) child]
  cases lowOK <;> cases highOK <;> cbv

/-- Universal weight-one path, including a failed low addition followed by
the actual second call and the final returned register in all cases. -/
theorem unit_weight (p : Nat → Option Fn) (id aid : Nat) (fn : p id = some (compiled aid))
    (adder : p aid = some Addition.compiled) (x : Comparison.Digits) (lo hi extra : Nat)
    (lowWord : lo < 2^64) (highWord : hi < 2^64) :
    let l := Addition.model 7 x 0 lo
    let h := Addition.model 5 l.2 2 hi
    observe p (extra+200) id [.words (Addition.normalized x), .word lo, .word hi, .word 1] (some 0) =
      some (.flag ((l.1 == 0) && (h.1 == 0)),some (.words (Addition.normalized h.2))) := by
  rw [intro_fast p id aid (extra+198) fn]
  have low := Addition.all_digits p aid adder x 0 lo (extra+47) lowWord
  rw [call_low p aid (extra+196) lo hi _ _ _ low]
  have high := Addition.all_digits p aid adder (Addition.model 7 x 0 lo).2 2 hi (extra+85) highWord
  exact call_high p aid (extra+190) lo hi _ _ _ _ high

theorem unit_value (p : Nat → Option Fn) (id aid : Nat) (fn : p id = some (compiled aid))
    (adder : p aid = some Addition.compiled) (x : Comparison.Digits) (lo hi extra : Nat)
    (lowWord : lo < 2^64) (highWord : hi < 2^64) (out : List Nat)
    (ok : observe p (extra+200) id [.words (Addition.normalized x), .word lo, .word hi, .word 1] (some 0) =
      some (.flag true,some (.words out))) :
    Limbs.Normal out ∧ Limbs.eval out = Limbs.eval (Addition.normalized x) + (lo + 2^64 * hi) := by
  let l := Addition.model 7 x 0 lo
  let h := Addition.model 5 l.2 2 hi
  have actual := unit_weight p id aid fn adder x lo hi extra lowWord highWord
  rw [ok] at actual
  change some (Val.flag true,some (Val.words out)) =
    some (Val.flag ((l.1 == 0) && (h.1 == 0)), some (Val.words (Addition.normalized h.2))) at actual
  have pair := Option.some.inj actual
  have bit : true = ((l.1 == 0) && (h.1 == 0)) := Val.flag.inj (congrArg Prod.fst pair)
  have ⟨lc,hc⟩ := Bool.and_eq_true_iff.mp bit.symm
  simp only [beq_iff_eq] at lc hc
  have output : out = Addition.normalized h.2 :=
    Val.words.inj (Option.some.inj (congrArg Prod.snd pair))
  rw [output]
  have low := Addition.conservation 7 x 0 lo (by decide)
  have high := Addition.conservation 5 l.2 2 hi (by decide)
  change Limbs.eval (Addition.normalized l.2) + Limbs.base^7*l.1 = _ at low
  change Limbs.eval (Addition.normalized h.2) + Limbs.base^7*h.1 = _ at high
  simp [lc] at low
  simp [hc] at high
  exact ⟨Addition.normal _, by rw [high, low]; simp [Limbs.base, Nat.add_assoc]⟩

end NativeProof.Product
