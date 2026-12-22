import Heap
import SchemaSyntax

/-! The eleven generic heap declarations of the rules-2 interface in typed
Core syntax. Keep the uninstantiated element type and its display spelling
as separate inputs. Scope, the spelling of user types and the Copy bound
on extension remain the responsibility of Core validation. -/
namespace Makoto.S1.Heap.Contracts

open Schema

def tag {α : Type} : Call α → HeapOp
  | .vecNew => .VecNew
  | .vecTryReserve .. => .VecTryReserve
  | .vecPush .. => .VecPush
  | .vecPop .. => .VecPop
  | .vecInsert .. => .VecInsert
  | .vecRemove .. => .VecRemove
  | .vecSwapRemove .. => .VecSwapRemove
  | .vecTruncate .. => .VecTruncate
  | .vecExtendFromSlice .. => .VecExtendFromSlice
  | .vecReverse .. => .VecReverse
  | .vecCapacity .. => .VecCapacity
  | .sliceSwap .. => .SliceSwap
  | .boxTryNew .. => .BoxTryNew
  | .sharedTryNew .. => .SharedTryNew
  | .sharedClone .. => .SharedClone
  | .memReplace .. => .MemReplace
  | .memSwap .. => .MemSwap

private def dummy : Span := ⟨4294967295, 0, 0⟩

private def loc (i : Nat) (ty : Ty) : Spec := ⟨.Local i, ty, dummy⟩
private def result (ty : Ty) : Spec := ⟨.Result, ty, dummy⟩
private def old (x : Spec) : Spec := ⟨.Old x, x.ty, dummy⟩
private def math (k : SpecKind) : Spec := ⟨k, .MathInt, dummy⟩
private def word : Ty := .Int .Usize
private def index (i : Nat) : Spec := math (.Lift (loc i word))
private def len (xs : Spec) : Spec := math (.SeqLen xs)
private def cap (v : Spec) : Spec := math (.Capacity v)
private def add (x y : Spec) : Spec := math (.Binary .Add x y)
private def prop (k : SpecKind) : Spec := ⟨k, .Bool, dummy⟩
private def cmp (k : SpecBinOp) (x y : Spec) : Spec := prop (.Binary k x y)
private def same := cmp .Eq
private def sequence (t : Ty) (k : SpecKind) : Spec := ⟨k, .Seq t, dummy⟩
private def view (t : Ty) (x : Spec) := sequence t (.View x)
private def get (t : Ty) (xs i : Spec) : Spec := ⟨.SeqIndex xs i, t, dummy⟩
private def allocation (t owner : Ty) (binder : String) : Spec :=
  prop (.Match (result (.Option owner)) [
    ⟨.Some (some ⟨0, binder, owner, none⟩), same ⟨.Bound 0, owner, dummy⟩ (loc 0 t)⟩,
    ⟨.None, prop (.Bool true)⟩])

private def intrinsic (s : Spec) : Clause := ⟨s, .Intrinsic, dummy⟩

private def row (op : HeapOp) (spelling name : String)
    (args : List (String × ParamMode × Ty)) (ret : Ty) (effects : List Effect)
    (pre post : List Spec) : Option Func :=
  some ⟨⟨"@builtin", name ++ "<" ++ spelling ++ ">"⟩, true, false, false, false, [],
    args.zipIdx.map (fun (a,i) => ⟨i,a.2.1⟩), ret,
    args.map (fun (n,_,t) => ⟨.Source n 0,t,false,false,dummy⟩),
    pre.map intrinsic, post.map intrinsic, none, [], effects, none,
    some (.Heap op), false, dummy⟩

/-- All clauses in source order, including the allocation failure arms.
Environment operations have a separate snapshot semantics. -/
def record (t : Ty) (spelling : String) (op : HeapOp) : Option Func :=
  let make := row op spelling
  let v := loc 0 (.Vec t)
  let xs := view t v
  let before := view t (old v)
  let stable := same (cap v) (cap (old v))
  let exclusive := ("v", ParamMode.RefMut, Ty.Vec t)
  let x := ("x", ParamMode.Value, t)
  let i := index 1
  match op with
  | .VecNew =>
    let r := result (.Vec t)
    make "vec_new" [] (.Vec t) [] []
      [same (view t r) (sequence t .SeqEmpty), same (cap r) (math (.Int "0"))]
  | .VecTryReserve =>
    let flag := result .Bool
    make "vec_try_reserve" [exclusive,("n",.Value,word)] .Bool [.Alloc] []
      [same xs before, cmp .Implies flag (cmp .Ge (cap v) (add (len before) i)),
       cmp .Implies (prop (.Not flag)) stable]
  | .VecPush =>
    make "vec_push" [exclusive,x] .Unit [] [cmp .Lt (len xs) (cap v)]
      [same xs (sequence t (.SeqPush before (loc 1 t))), stable]
  | .VecExtendFromSlice =>
    let s := view t (loc 1 (.Slice t))
    make "vec_extend_from_slice" [exclusive,("s",.Ref,.Slice t)] .Unit []
      [cmp .Le (add (len xs) (len s)) (cap v)]
      [same xs (sequence t (.SeqConcat before s)), stable]
  | .VecRemove =>
    let left := sequence t (.SeqSubrange before (math (.Int "0")) i)
    let right := sequence t (.SeqSubrange before (add i (math (.Int "1"))) (len before))
    make "vec_remove" [exclusive,("i",.Value,word)] t [] [cmp .Lt i (len xs)]
      [same (result t) (get t before i), same xs (sequence t (.SeqConcat left right)), stable]
  | .VecCapacity =>
    make "vec_capacity" [("v",.Ref,.Vec t)] word [] []
      [same (math (.Lift (result word))) (cap v)]
  | .SliceSwap =>
    let s := loc 0 (.Slice t)
    let start := view t (old s)
    let j := index 2
    let first := sequence t (.SeqUpdate start i (get t start j))
    make "slice_swap" [("s",.RefMut,.Slice t),("i",.Value,word),("j",.Value,word)] .Unit []
      [cmp .Lt i (len (view t s)), cmp .Lt j (len (view t s))]
      [same (len (view t s)) (len start),
       same (view t s) (sequence t (.SeqUpdate first j (get t start i)))]
  | .BoxTryNew =>
    make "box_try_new" [x] (.Option (.Box t)) [.Alloc] [] [allocation t (.Box t) "b"]
  | .SharedTryNew =>
    make "shared_try_new" [x] (.Option (.Shared t)) [.Alloc] [] [allocation t (.Shared t) "s"]
  | .SharedClone =>
    make "shared_clone" [("s",.Ref,.Shared t)] (.Shared t) [] []
      [same (result (.Shared t)) (loc 0 (.Shared t))]
  | .MemReplace =>
    make "mem_replace" [("p",.RefMut,t),x] t [] []
      [same (result t) (old (loc 0 t)), same (loc 0 t) (loc 1 t)]
  | .VecPop | .VecInsert | .VecSwapRemove | .VecTruncate | .VecReverse | .MemSwap
  | .VecEnvCopy | .EnvLookup => none

theorem coverage {α : Type} (op : Call α) (t : Ty) (s : String) :
    (record t s (tag op)).isSome = declared op := by cases op <;> rfl

end Makoto.S1.Heap.Contracts
