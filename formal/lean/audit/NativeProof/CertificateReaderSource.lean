-- Generated from toolchain/nativeproof/np_cert.mkt and its helpers by certificate_writer.sh.
import audit.NativeProof.CertificateWriterSource

namespace NativeProof.CertificateReaderSource
open WriterMachine CertificateWriterSource
set_option linter.unusedVariables false

def cert_value.NONE : Nat := 18446744073709551615
def cert_value.NULL : Nat := 0
def cert_value.BOOL : Nat := 1
def cert_value.INTEGER : Nat := 2
def cert_value.STRING : Nat := 3
def cert_value.ARRAY : Nat := 4
def cert_value.TABLE : Nat := 5
def cert_value.FLOAT : Nat := 6
def cert_value.DATETIME : Nat := 7
def cert_value.DEPTH : Nat := 1024
def cert_value.ROW : Nat := 14
def cert_value.KIND : Nat := 0
def cert_value.TEXT : Nat := 1
def cert_value.TEXT_END : Nat := 2
def cert_value.KEY : Nat := 3
def cert_value.KEY_END : Nat := 4
def cert_value.KEY_LO : Nat := 5
def cert_value.KEY_HI : Nat := 6
def cert_value.LO : Nat := 7
def cert_value.HI : Nat := 8
def cert_value.FIRST : Nat := 9
def cert_value.LAST : Nat := 10
def cert_value.NEXT : Nat := 11
def cert_value.SIZE : Nat := 12
def cert_value.ORIGIN : Nat := 13
def cert_digest.SIZE : Nat := 71

def is_digest (e : Env) (s' : Bytes) : Option Bool :=
  (if decide (s'.length ≠ cert_digest.SIZE) then some true else
  (slice s' 0 7).bind fun t1 =>
  some (!(decide (t1 = [115, 104, 97, 50, 53, 54, 58])))).bind fun t2 =>
  if t2 then
    some false
  else
  after some (scan (cert_digest.SIZE - 7) (fun i' () =>
      let i' := 7 + i'
      (item8 s' i').bind fun t3 =>
      (if decide (t3 < 48) then some true else
      (item8 s' i').bind fun t4 =>
      some (decide (t4 > 57))).bind fun t5 =>
      (if t5 then
      (item8 s' i').bind fun t6 =>
      (if decide (t6 < 97) then some true else
      (item8 s' i').bind fun t7 =>
      some (decide (t7 > 102))).bind fun t8 =>
      some (t8) else some false).bind fun t9 =>
      if t9 then
        some (.done false)
      else
      some (.more ())) ()) fun () =>
  some true

def blank (e : Env) : Option Certificate :=
  let c' := ({ profile := [], base := [], id := [], goal := [], translation := DIRECT, components := [], cuts := [], steps := [], prepared := false, weights := [], ends := [] } : Certificate)
  some c'

def position (e : Env) (list' : Bytes) (word' : Bytes) : Option Nat :=
  let index' := 0
  let from' := 0
  after some (scan list'.length (fun i' (index', from') =>
      (item8 list' i').bind fun t1 =>
      if decide (t1 ≠ 32) then
        some (.more (index', from'))
      else
      (sub i' from').bind fun t2 =>
      after (fun r => some (.done r)) (if decide (t2 = word'.length) then
        let same' := true
        (each word'.length (fun j' same' =>
            (add from' j').bind fun t3 =>
            (item8 list' t3).bind fun t4 =>
            (item8 word' j').bind fun t5 =>
            (if decide (t4 ≠ t5) then
              let same' := false
              some same'
            else some same').bind fun same' =>
            some same') same').bind fun same' =>
        if same' then
          some (.done index')
        else
        some (.more ())
      else some (.more ())) fun () =>
      (add i' 1).bind fun t6 =>
      let from' := t6
      (add index' 1).bind fun index' =>
      some (.more (index', from'))) (index', from')) fun (index', from') =>
  some UNKNOWN

def translation_code (e : Env) (word' : Bytes) : Option Nat :=
  (position e TRANSLATIONS word').bind fun t1 =>
  let code' := t1
  if decide (code' ≠ UNKNOWN) then
    some code'
  else
  (position e MORE word').bind fun t2 =>
  let more' := t2
  if decide (more' = UNKNOWN) then
    some more'
  else
  (add more' FIRST).bind fun t3 =>
  some t3

def translation (e : Env) (d' : Document) (n' : Nat) : Option Nat :=
  if decide (d'.kind n' ≠ cert_value.STRING) then
    some UNKNOWN
  else
  let word' := d'.text n'
  (translation_code e word').bind fun t1 =>
  some t1

def small (e : Env) (d' : Document) (n' : Nat) (most' : Int) : Option Nat :=
  if decide (n' = cert_value.NONE) || decide (d'.kind n' ≠ cert_value.INTEGER) then
    some UNKNOWN
  else
  let v' := d'.value n'
  if decide (v' < 0) || decide (v' > most') then
    some UNKNOWN
  else
  (toWord v').bind fun t1 =>
  some t1

def step (e : Env) (d' : Document) (n' : Nat) (out' : List Nat) : Option (Bool × List Nat) :=
  if decide (d'.kind n' = cert_value.STRING) then
    let word' := d'.text n'
    (position e STEPS word').bind fun t1 =>
    let code' := t1
    if decide (code' = UNKNOWN) || decide (code' = BY) || decide (code' = SPLIT) || decide (code' = PREMISE) || decide (code' = SPECIALIZE) || decide (code' = WITNESS_VAR) || decide (code' = EXISTS_VALUE) || decide (code' = CALL) || decide (code' = CONDITION) then
      some (false, out')
    else
    (push e out' code').bind fun out' =>
    (push e out' 0).bind fun out' =>
    (push e out' 0).bind fun out' =>
    some (true, out')
  else
  if decide (d'.kind n' ≠ cert_value.TABLE) || decide (d'.size n' ≠ 1) then
    some (false, out')
  else
  let m' := d'.first n'
  if d'.key_is m' [98, 121] then
    (translation e d' m').bind fun t2 =>
    let t' := t2
    if decide (t' = UNKNOWN) then
      some (false, out')
    else
    (push e out' BY).bind fun out' =>
    (push e out' t').bind fun out' =>
    (push e out' 0).bind fun out' =>
    some (true, out')
  else
  if d'.key_is m' [115, 112, 101, 99, 105, 97, 108, 105, 122, 101] then
    if decide (d'.kind m' ≠ cert_value.ARRAY) || decide (d'.size m' ≠ 2) then
      some (false, out')
    else
    let one' := d'.first m'
    (small e d' one' 65535).bind fun t3 =>
    let a' := t3
    (small e d' (d'.next one') 65535).bind fun t4 =>
    let b' := t4
    if decide (a' = UNKNOWN) || decide (b' = UNKNOWN) then
      some (false, out')
    else
    (push e out' SPECIALIZE).bind fun out' =>
    (push e out' a').bind fun out' =>
    (push e out' b').bind fun out' =>
    some (true, out')
  else
  if d'.key_is m' [101, 120, 105, 115, 116, 115] then
    if decide (d'.kind m' ≠ cert_value.INTEGER) then
      some (false, out')
    else
    let v' := d'.value m'
    if decide (v' < (-32768)) || decide (v' > 32767) then
      some (false, out')
    else
    (push e out' EXISTS_VALUE).bind fun out' =>
    (push e out' (wrapWord v')).bind fun out' =>
    (push e out' 0).bind fun out' =>
    some (true, out')
  else
  let code' := UNKNOWN
  (if d'.key_is m' [115, 112, 108, 105, 116] then
    let code' := SPLIT
    some code'
  else if d'.key_is m' [112, 114, 101, 109, 105, 115, 101] then
    let code' := PREMISE
    some code'
  else if d'.key_is m' [119, 105, 116, 110, 101, 115, 115, 95, 118, 97, 114] then
    let code' := WITNESS_VAR
    some code'
  else if d'.key_is m' [99, 97, 108, 108] then
    let code' := CALL
    some code'
  else if d'.key_is m' [99, 111, 110, 100, 105, 116, 105, 111, 110] then
    let code' := CONDITION
    some code'
  else some code').bind fun code' =>
  (small e d' m' 65535).bind fun t5 =>
  let v' := t5
  if decide (code' = UNKNOWN) || decide (v' = UNKNOWN) then
    some (false, out')
  else
  (push e out' code').bind fun out' =>
  (push e out' v').bind fun out' =>
  (push e out' 0).bind fun out' =>
  some (true, out')

def member (e : Env) (d' : Document) (m' : Nat) (c' : Certificate) (found' : Nat) : Option (Bool × Certificate × Nat) :=
  if d'.key_is m' [112, 114, 101, 112, 97, 114, 101, 100] then
    if decide (d'.kind m' ≠ cert_value.BOOL) then
      some (false, c', found')
    else
    let c' := { c' with prepared := d'.is_true m' }
    some (true, c', found')
  else
  if d'.key_is m' [116, 114, 97, 110, 115, 108, 97, 116, 105, 111, 110] then
    (translation e d' m').bind fun t1 =>
    let c' := { c' with translation := t1 }
    (add found' 1).bind fun found' =>
    some (decide (c'.translation ≠ UNKNOWN), c', found')
  else
  if decide (d'.kind m' = cert_value.STRING) then
    let words' := d'.text m'
    (add found' 1).bind fun found' =>
    if d'.key_is m' [112, 114, 111, 102, 105, 108, 101] then
      (cat e c'.profile words').bind fun t2 =>
      let c' := { c' with profile := t2 }
      some (true, c', found')
    else
    if d'.key_is m' [105, 100] then
      (cat e c'.id words').bind fun t3 =>
      let c' := { c' with id := t3 }
      some (true, c', found')
    else
    if d'.key_is m' [98, 97, 115, 101] then
      (cat e c'.base words').bind fun t4 =>
      let c' := { c' with base := t4 }
      (is_digest e words').bind fun t5 =>
      some (t5, c', found')
    else
    if d'.key_is m' [103, 111, 97, 108] then
      (cat e c'.goal words').bind fun t6 =>
      let c' := { c' with goal := t6 }
      (is_digest e words').bind fun t7 =>
      some (t7, c', found')
    else
    some (false, c', found')
  else
  if decide (d'.kind m' ≠ cert_value.ARRAY) then
    some (false, c', found')
  else
  let n' := d'.first m'
  if d'.key_is m' [99, 111, 109, 112, 111, 110, 101, 110, 116, 115] then
    after some (spin (fun (c', n') =>
        some (decide (n' ≠ cert_value.NONE)))
      (fun (c', n') =>
        (translation e d' n').bind fun t8 =>
        let v' := t8
        if decide (v' = UNKNOWN) then
          some (.done (false, c', found'))
        else
        (push e c'.components v').bind fun t9 =>
        let c' := { c' with components := t9 }
        let n' := d'.next n'
        some (.more (c', n'))) e.fuel (c', n')) fun (c', n') =>
    some (true, c', found')
  else
  if d'.key_is m' [99, 117, 116, 115] then
    after some (spin (fun (c', n') =>
        some (decide (n' ≠ cert_value.NONE)))
      (fun (c', n') =>
        (small e d' n' 4294967295).bind fun t10 =>
        let v' := t10
        if decide (v' = UNKNOWN) then
          some (.done (false, c', found'))
        else
        (push e c'.cuts v').bind fun t11 =>
        let c' := { c' with cuts := t11 }
        let n' := d'.next n'
        some (.more (c', n'))) e.fuel (c', n')) fun (c', n') =>
    some (true, c', found')
  else
  if d'.key_is m' [115, 116, 101, 112, 115] then
    after some (spin (fun (c', n') =>
        some (decide (n' ≠ cert_value.NONE)))
      (fun (c', n') =>
        (step e d' n' c'.steps).bind fun (t12, t13) =>
        let c' := { c' with steps := t13 }
        if !t12 then
          some (.done (false, c', found'))
        else
        let n' := d'.next n'
        some (.more (c', n'))) e.fuel (c', n')) fun (c', n') =>
    some (true, c', found')
  else
  if !(d'.key_is m' [119, 101, 105, 103, 104, 116, 115]) then
    some (false, c', found')
  else
  (add found' 1).bind fun found' =>
  after some (spin (fun (c', n') =>
      some (decide (n' ≠ cert_value.NONE)))
    (fun (c', n') =>
      if decide (d'.kind n' ≠ cert_value.ARRAY) then
        some (.done (false, c', found'))
      else
      let w' := d'.first n'
      after (fun r => some (.done r)) (spin (fun (c', w') =>
          some (decide (w' ≠ cert_value.NONE)))
        (fun (c', w') =>
          (small e d' w' 9223372036854775807).bind fun t14 =>
          let v' := t14
          if decide (v' = UNKNOWN) then
            some (.done (false, c', found'))
          else
          (push e c'.weights v').bind fun t15 =>
          let c' := { c' with weights := t15 }
          let w' := d'.next w'
          some (.more (c', w'))) e.fuel (c', w')) fun (c', w') =>
      (push e c'.ends c'.weights.length).bind fun t16 =>
      let c' := { c' with ends := t16 }
      let n' := d'.next n'
      some (.more (c', n'))) e.fuel (c', n')) fun (c', n') =>
  some (true, c', found')

def decode (e : Env) (bytes' : Bytes) (c' : Certificate) : Option (Bool × Certificate) :=
  if decide (bytes'.length > MAX_BYTES) then
    some (false, c')
  else
  (e.utf8_problem bytes').bind fun t1 =>
  let bad' := t1
  if decide (bad'.length ≠ 0) then
    some (false, c')
  else
  (e.new).bind fun t2 =>
  let d' := t2
  let problem' := []
  (e.parse bytes' d' problem').bind fun (t3, d', problem') =>
  let root' := t3
  if decide (root' = cert_value.NONE) || decide (d'.kind root' ≠ cert_value.TABLE) then
    some (false, c')
  else
  let found' := 0
  let m' := d'.first root'
  after some (spin (fun (c', found', m') =>
      some (decide (m' ≠ cert_value.NONE)))
    (fun (c', found', m') =>
      (member e d' m' c' found').bind fun (t4, c', found') =>
      if !t4 then
        some (.done (false, c'))
      else
      let m' := d'.next m'
      some (.more (c', found', m'))) e.fuel (c', found', m')) fun (c', found', m') =>
  some (decide (found' = 6), c')

end NativeProof.CertificateReaderSource
