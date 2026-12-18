/- The public contracts of the ten Windows console packages.
   An index is part of the claim: a call to another same-typed function
   must not discharge a contract for this one. -/
import Sealed

namespace Windows.Sealed
open NativeProof.CoreJson

private def octet : Interface :=
  let code := var size 0 "code"
  let last := eq code (num size 255)
  let eof := eq code (num size 256)
  ⟨"main", [
    { idx := 5, name := "boundary", args := [val "code" size], ret := u8,
      pre := [either last eof],
      post := [imp last (eq (result u8) (num u8 0)), imp eof (eq (result u8) (num u8 77))] }]⟩

private def pair : Interface :=
  let left := view u8 (var (slice u8) 0 "left")
  let right := view u8 (var (slice u8) 1 "right")
  let first := var u8 2 "first"
  let second := var u8 3 "second"
  let slots := fun a b => both (eq (get u8 left (num math 0)) a) (eq (get u8 right (num math 0)) b)
  ⟨"main", [
    { idx := 5, name := "difference",
      args := [refMut "left" (slice u8), refMut "right" (slice u8), val "first" u8, val "second" u8],
      ret := u8, pre := [both (eq (len left) (num math 4)) (eq (len right) (num math 3)),
        slots (num u8 0) (num u8 0)],
      post := [slots first second, eq (result u8) (minus first second)] }]⟩

private def workspace : Interface :=
  let plusFn := fun a b => call u8 0 "plus" [a,b]
  let total := fun x i => call u8 1 "total" [x,i]
  let a := var u8 0 "a"
  let b := var u8 1 "b"
  let data := var (seqTy u8) 0 "data"
  let k := var math 1 "n"
  let contribution := plus (paren (machine "U8" "Cast" "n as u8" [k])) (num u8 1)
  let updated := expr (seqTy u8) ("data.update(n, " ++ contribution.text ++ ")")
    (tag "SeqUpdate" (.arr [data.core,k.core,contribution.core]))
  let left := var u8 0 "left"
  let right := var u8 1 "right"
  let buf := var (slice u8) 0 "buf"
  let n := var size 1 "n"
  let before := view u8 (old (slice u8) buf)
  let after := view u8 buf
  let i := bound math 0 "i"
  let slot := fun (j : Nat) => eq (get u8 after (num math j)) (num u8 (j+1))
  let cases := (List.range 7).map fun j =>
    let writes := (List.range j).foldl (fun prev r => both prev (slot (r+2))) (slot 1)
    imp (eq n (num size (j+1))) (if j == 0 then writes else paren writes)
  ⟨"main", [
    { idx := 0, name := "plus", args := [val "a" u8, val "b" u8], ret := u8, model := some (plus a b) },
    { idx := 1, name := "total", args := [val "data" (seqTy u8), val "n" math], ret := u8,
      pre := [both (chain math math true (num math 0) k (len data)) (lt k (num math 8))],
      decreases := [k], model := some (iteTerm u8 (eq k (num math 0))
        (plus (get u8 data (num math 0)) (num u8 1))
        (plusFn (plusFn (get u8 data k) (total updated (sub k (num math 1)))) contribution)) },
    { idx := 5, name := "accumulate", args := [val "left" u8, val "right" u8], ret := u8,
      post := [eq (result u8) (plus left right), eq (result u8) (plusFn left right)] },
    { idx := 6, name := "visit", args := [refMut "buf" (slice u8), val "n" size], ret := u8,
      pre := [both (lt (lift n) (len after)) (lt (lift n) (num math 8))],
      post := [slot 0, imp (eq n (num size 0)) (eq (result u8) (plus (get u8 before (num math 0)) (num u8 1))),
        eq (result u8) (total before (castInt n)),
        all [range 0 "i" (add (lift n) (num math 1)) (len after)] (eq (get u8 after i) (get u8 before i))]
        ++ cases, decreases := [lift n] }]⟩

private def mask : Interface :=
  let x := var u32 0 "x"
  let m := var u32 1 "m"
  let args := [val "x" u32, val "m" u32]
  ⟨"mask", [
    { idx := 0, name := "toggled", args, ret := u32, model := some (xor32 x m) },
    { idx := 7, name := "toggle", args, ret := u32,
      post := [eq (result u32) (call u32 0 "toggled" [x,m])] }]⟩

private def codec : Interface :=
  let push := fun (s v : Term) => expr (seqTy math) (s.text ++ ".push(" ++ v.text ++ ")")
    (tag "SeqPush" (.arr [s.core,v.core]))
  let empty := expr (seqTy math) "Seq::empty()" (.str "SeqEmpty")
  let x := var math 0 "x"
  let k := num math 256
  let encodeByte := fun j => eq (lift (get u8 (view u8 (result bytes)) j))
    (get math (call (seqTy math) 0 "encode_spec" [castInt (var u16 0 "x")]) j)
  let arg := fun j => castInt (get u8 (view u8 (var bytes 0 "b")) (num math j))
  ⟨"codec", [
    { idx := 0, name := "encode_spec", args := [val "x" math], ret := seqTy math,
      model := some (push (push empty (mod x k)) (div x k)) },
    { idx := 1, name := "decode_spec", args := [val "lo" math, val "hi" math], ret := math,
      model := some (add (var math 0 "lo") (mul k (var math 1 "hi"))) },
    { idx := 8, name := "encode", args := [val "x" u16], ret := bytes,
      post := [encodeByte (num math 0), encodeByte (num math 1)] },
    { idx := 9, name := "decode", args := [val "b" bytes], ret := u16,
      post := [eq (lift (result u16)) (call math 1 "decode_spec" [arg 0,arg 1])] }]⟩

private def wire : Interface :=
  ⟨"wire", [
    { idx := 10, name := "round_trip", args := [val "x" u16], ret := u16,
      post := [eq (result u16) (var u16 0 "x")] }]⟩

private def divrem : Interface :=
  let x := var i32 0 "x"
  let y := var i32 1 "y"
  let args := [val "x" i32,val "y" i32]
  let v := var math 0 "v"
  let nz := ne y (num i32 0)
  let minVal := expr i32 "i32::MIN" (tag "IntMin" (.str "I32"))
  let defined := call boolean 0 "defined" [x,y]
  let quotient := call math 2 "tquot" [x,y]
  let post := fun s value => casesOf i32 s
    (both defined (eq (lift (bound i32 0 s)) value)) (inv defined)
  ⟨"divrem", [
    { idx := 0, name := "defined", args, ret := boolean,
      model := some (both nz (inv (paren (both (eq x minVal) (eq y (num i32 (-1))))))) },
    { idx := 1, name := "abs", args := [val "v" math], ret := math,
      model := some (iteTerm math (lt v (num math 0)) (neg v) v) },
    { idx := 2, name := "tquot", args, ret := math, pre := [nz],
      model := some (iteTerm math (ge (lift x) (num math 0)) (div (lift x) (lift y))
        (neg (paren (div (neg (lift x)) (lift y))))) },
    { idx := 3, name := "trem", args, ret := math, pre := [nz],
      model := some (sub (lift x) (mul quotient (lift y))) },
    { idx := 9, name := "quot", args, ret := option i32, post := [post "q" quotient] },
    { idx := 10, name := "rem", args, ret := option i32, post := [post "r" (call math 3 "trem" [x,y])] }]⟩

private def fill : Interface :=
  let a := var (slice u32) 0 "a"
  let data := view u32 a
  let lo := var size 1 "lo"
  let hi := var size 2 "hi"
  let i := bound math 3 "i"
  let j := bound math 4 "i"
  ⟨"buffer", [
    { idx := 9, name := "fill",
      args := [refMut "a" (slice u32), val "lo" size, val "hi" size, val "v" u32], ret := unit,
      pre := [chain size size false lo hi (len data)], post := [
        all [range 3 "i" (lift lo) (lift hi)] (eq (get u32 data i) (var u32 3 "v")),
        all [range 4 "i" (num math 0) (len data)]
          (imp (paren (either (lt j (lift lo)) (le (lift hi) j)))
            (eq (get u32 data j) (get u32 (view u32 (old (slice u32) a)) j)))] }]⟩

private def search : Interface :=
  let a := var (seqTy u32) 0 "a"
  let data := view u32 (var (slice u32) 0 "data")
  let target := var u32 1 "target"
  let i := bound math 0 "i"
  let j := bound math 1 "j"
  let k := lift (bound size 0 "k")
  ⟨"search", [
    { idx := 0, name := "sorted", args := [val "a" (seqTy u32)], ret := boolean,
      model := some (all [range 0 "i" (num math 0) (len a), range 1 "j" i (len a)]
        (le (lift (get u32 a i)) (lift (get u32 a j)))) },
    { idx := 10, name := "binary_search", args := [shared "data" (slice u32),val "target" u32],
      ret := option size, pre := [call boolean 0 "sorted" [data]],
      post := [casesOf size "k" (both (lt k (len data)) (eq (get u32 data k) target))
        (all [range 1 "i" (num math 0) (len data)] (ne (get u32 data (bound math 1 "i")) target))] }]⟩

private def succeeds (src dst amount : Term) :=
  let maxVal := expr u64 "u64::MAX" (tag "IntMax" (.str "U64"))
  iff (result boolean) (both (ge (lift (old u64 src)) amount)
    (le (add (lift (old u64 dst)) amount) (lift maxVal)))

private def transfer : Interface :=
  let src := var u64 0 "from"
  let dst := var u64 1 "to"
  let amount := lift (var u64 2 "amount")
  let sum := fun a b => add (lift a) (lift b)
  ⟨"bank", [
    { idx := 9, name := "transfer",
      args := [refMut "from" u64,refMut "to" u64,val "amount" u64], ret := boolean,
      post := [
        imp (result boolean) (both (eq (lift src) (sub (lift (old u64 src)) amount))
          (eq (lift dst) (add (lift (old u64 dst)) amount))),
        imp (inv (result boolean)) (both (eq src (old u64 src)) (eq dst (old u64 dst))),
        succeeds src dst amount, eq (sum src dst) (sum (old u64 src) (old u64 dst))] }]⟩

private def ledger : Interface :=
  let s := var (seqTy u64) 0 "s"
  let last := sub (len s) (num math 1)
  let subrange := expr (seqTy u64) ("s.subrange(0, " ++ last.text ++ ")")
    (tag "SeqSubrange" (.arr [s.core,(num math 0).core,last.core]))
  let sum := fun x => call math 0 "sum" [x]
  let a := var (slice u64) 0 "ledger"
  let data := view u64 a
  let before := view u64 (old (slice u64) a)
  let x := var size 1 "from"
  let y := var size 2 "to"
  let src := get u64 data (lift x)
  let dst := get u64 data (lift y)
  let amount := lift (var u64 3 "amount")
  let i := bound math 0 "i"
  ⟨"ledger", [
    { idx := 0, name := "sum", args := [val "s" (seqTy u64)], ret := math,
      decreases := [len s], model := some (iteTerm math (eq (len s) (num math 0)) (num math 0)
        (add (sum subrange) (lift (get u64 s last)))) },
    { idx := 8, name := "transfer", ret := boolean,
      args := [refMut "ledger" (slice u64),val "from" size,val "to" size,val "amount" u64],
      pre := [both (both (lt (lift x) (len data)) (lt (lift y) (len data))) (ne x y)],
      post := [
        imp (result boolean) (eq (lift src) (sub (lift (old u64 src)) amount)),
        imp (result boolean) (eq (lift dst) (add (lift (old u64 dst)) amount)),
        imp (inv (result boolean)) (eq data before), succeeds src dst amount,
        all [range 0 "i" (num math 0) (len data)] (imp (both (ne i (lift x)) (ne i (lift y)))
          (eq (get u64 data i) (old u64 (get u64 data i)))),
        eq (sum data) (sum before)] }]⟩

inductive Suite where
  | octet | pair | workspace | mask | codec | divrem | fill | search | transfer | ledger

def interfaces : Suite → List Interface
  | .octet => [octet]
  | .pair => [pair]
  | .workspace => [workspace]
  | .mask => [mask]
  | .codec => [codec, wire]
  | .divrem => [divrem]
  | .fill => [fill]
  | .search => [search]
  | .transfer => [transfer]
  | .ledger => [ledger]

def Suite.package : Suite → String
  | .octet => "octet"
  | .pair => "pair"
  | .workspace => "workspace"
  | .mask => "mask"
  | .codec => "codec"
  | .divrem => "divrem"
  | .fill => "fill"
  | .search => "search"
  | .transfer => "transfer"
  | .ledger => "ledger"

def matchesCore (s : Suite) (j : J) : Prop :=
  field j "package" = some (.str s.package) ∧
  field j "consts" = some (.arr []) ∧ field j "types" = some (.arr []) ∧
  projectCore ((interfaces s).map Interface.path) j = some (describe (interfaces s))

-- A proof about one tree and one projected program applies to *every*
-- successful decoding of the same Core bytes. The existence condition
-- excludes a vacuous proof for an unsupported program.
structure Checked {α : Type} (decode : J → Option α) (meaning : Suite → α → Prop)
    (s : Suite) (files : Files) (raw : CoreBytes.Bytes) : Prop where
  source : read files = spell (interfaces s)
  typed : ∀ depth j, CoreBytes.encode depth j = some raw → matchesCore s j
  admitted : ∃ p, CoreBytes.Projected raw decode p
  correct : ∀ p, CoreBytes.Projected raw decode p → meaning s p

theorem check {α : Type} {decode : J → Option α} {meaning : Suite → α → Prop}
    {s : Suite} {files : Files} {raw : CoreBytes.Bytes} {depth : Nat} {tree : J} {p : α}
    (encoded : CoreBytes.encode depth tree = some raw)
    (decoded : decode tree = some p)
    (surface : read files = spell (interfaces s))
    (contract : matchesCore s tree)
    (proof : meaning s p) : Checked decode meaning s files raw := by
  have ok : CoreBytes.Projected raw decode p := ⟨depth,tree,encoded,decoded⟩
  refine ⟨surface, ?_, ⟨p,ok⟩, ?_⟩
  · intro k j h
    cases CoreBytes.encode_injective encoded h
    exact contract
  · intro q other
    cases ok.unique other
    exact proof

end Windows.Sealed
