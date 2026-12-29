import CrcLaneImage
namespace CrcLaneDecode
open Makoto.Crc64 Makoto.Crc64Fold Norito.Crc64Machine Norito.Crc64Schedule CrcLanes
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
structure Group where
  copy : Bool
  absorb : Bool
  n : Nat
  deriving DecidableEq, Inhabited
def group : Nat → Option Group
$groups$  | _ => none
def remW (w : Wide) := laneRemainder (lo w) (hi w)
def fromLive (n : Nat) (s : Option Live) (v src : Nat → Wide) :=
  s.map fun t => (List.range n).map fun i => remW ((t.ends[i]!).denote v src)
def outputs : Nat → (Nat → Wide) → (Nat → Wide) → Option (List Word)
$outputs$  | _ => fun _ _ => none
def left (g : Group) (v src : Nat → Wide) (i : Nat) : Word :=
  remW (if 8 ≤ g.n then v ((lanes g.copy)[i]!) else (Residual.original g.copy g.absorb g.n i).denote v src)
def right (g : Group) (v src : Nat → Wide) (i : Nat) : Word :=
  remW (if 8 ≤ g.n then (if g.absorb then src i else v ((lanes g.copy)[i+g.n]!))
        else (Residual.operand g.copy g.absorb g.n i).denote v src)
def regList (g : Group) (r : Nat → Word) := (List.range g.n).map r
def checked (p : Nat) (g : Group) := ∀ v src, outputs p v src =
  some (joinLanes g.n (regList g (left g v src)) (regList g (right g v src)))
$theorems$theorem qualified {p g} (hit : group p = some g) : checked p g := by
  unfold group at hit; split at hit
$cases$  · contradiction
def wordAt (cs : List Chunk) (i : Nat) : Wide := match cs[i]? with
  | some c => (little c.high) ++ (little c.low)
  | none => 0
theorem sourceWords (g : Group) (mode : g.absorb = true) (v : Nat → Wide)
    (cs : List Chunk) (len : cs.length = g.n) :
    regList g (right g v (wordAt cs)) = cs.map Chunk.residue := by
  apply List.ext_getElem
  · simp [regList,len]
  · intro i _ bound
    have inside : i < cs.length := by simpa using bound
    simp [regList,right,mode,Residual.operand,Expr.denote,wordAt,inside,
      remW,Chunk.residue,lo,hi,BitVec.extractLsb'_append_eq_left]
    rw [@BitVec.setWidth_append_eq_right 64 64 (little _) (little _), @BitVec.extractLsb'_append_eq_left 64 64 (little _) (little _)]
inductive RegisterStep (p : Nat) : Action → List Word → List Byte → List Word → List Byte → Prop
  | hold (live tail) : RegisterStep p .hold live tail live tail
  | load (live tail) (cs : List Chunk) : RegisterStep p (.load cs.length) live (cs.flatMap Chunk.bytes ++ tail)
      (live ++ cs.map Chunk.residue) tail
  | merge (hit : group p = some g) (mode : g.absorb = false) (v src) (tail)
      (raw : outputs p v src = some result) :
      RegisterStep p (.merge g.n) (regList g (left g v src) ++ regList g (right g v src)) tail result tail
  | absorb (hit : group p = some g) (mode : g.absorb = true) (v) (tail) (cs : List Chunk)
      (len : cs.length = g.n) (raw : outputs p v (wordAt cs) = some result) :
      RegisterStep p (.absorb g.n) (regList g (left g v (wordAt cs))) (cs.flatMap Chunk.bytes ++ tail) result tail
theorem projection {p a l r out rest} (step : RegisterStep p a l r out rest) : Step a l r out rest := by
  cases step with
  | hold => exact .hold _ _
  | load => exact .load _ _ _
  | merge hit _ v src tail raw =>
    rw [qualified hit v src] at raw; obtain rfl := Option.some.inj raw
    apply Step.merge <;> simp [regList]
  | absorb hit mode v tail cs len raw =>
    rw [qualified hit v (wordAt cs),sourceWords _ mode v cs len] at raw; obtain rfl := Option.some.inj raw
    exact Step.absorb _ cs (by simp [regList]) len _
#print axioms qualified
#print axioms projection
inductive Finish : Nat → Word → Word → Prop
$finals$theorem finalRegister {p last x8} (run : Finish p last x8) : x8 = last := by
  cases run with
$finish$#print axioms finalRegister
end CrcLaneDecode
