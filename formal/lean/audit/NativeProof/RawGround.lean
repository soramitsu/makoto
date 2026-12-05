import audit.NativeProof.GroundTerms
import audit.NativeProof.RawGroundSource

namespace NativeProof.RawGround
open GroundSource GroundValues

inductive Kind where | integer | natural | proposition | boolean | unit | integers | other deriving DecidableEq
inductive V where
  | z (n : Int) | n (n : Nat) | p (b : Bool) | b (b : Bool) | unitValue | xs (s : List Int)
  deriving DecidableEq
def kind : V → Kind
  | .z _ => .integer | .n _ => .natural | .p _ => .proposition
  | .b _ => .boolean | .unitValue => .unit | .xs _ => .integers

/-- Ukehi's Nat literals are explicit arguments, with no Makoto carrier. -/
def carrier (v : V) : Option Kind := if kind v=.natural then none else some (kind v)
abbrev Env := Nat → Option V
def assign (ρ : Env) (i : Nat) (v : V) : Env := fun j => if j=i then some v else ρ j

inductive Unary where | neg | notP | notB deriving DecidableEq
inductive Form where | ordinary | dependent (proof : Nat) | typed (k : Kind) | typedDependent (k : Kind) (proof : Nat)
def Form.annotation : Form → Option Kind | .typed k | .typedDependent k _ => some k | _ => none
def Form.witness : Form → Option Nat | .dependent i | .typedDependent _ i => some i | _ => none

inductive Raw where
  | var (i : Nat) | int (v : Int) | nat (v : Int) | prop (b : Bool) | bool (b : Bool) | unit
  | const (name : String) | app (fn : Raw) (xs : List Raw) | list (elem : Kind) (xs : List Raw)
  | unary (op : Unary) (x : Raw) | infixOp (op : Infix) (a b : Raw)
  | letE (id : Nat) (k : Kind) (rhs body : Raw) | ite (form : Form) (cond a b : Raw) | unsupported

inductive Prim where
  | number (op : Arithmetic) | power | word (op : BitOp)
  | less | not | eq | conjunction | disjunction | implies | equiv | decide
  | length | get | update | subrange | push | concat | replicate
  | list | reject
  deriving DecidableEq

universe u v
/-- The syntax walk is common to the three interpretations. Variable and
binder operations remain on tagged values, preserving Prop versus Bool. -/
structure Algebra (M : Type → Type u) where
  pure : {α : Type} → α → M α
  stop : {α : Type} → M α
  bind : {α β : Type} → M α → (α → M β) → M β
  primitive : Prim → List V → M V

def fromOption (a : Algebra M) : Option α → M α | some x => a.pure x | none => a.stop

def visitArgs (a : Algebra M) (visit : Raw → M V) : List Raw → M (List V)
  | [] => a.pure []
  | x::xs => a.bind (visit x) (fun v => a.bind (visitArgs a visit xs) (fun vs => a.pure (v::vs)))

def trueOf : V → Option Bool | .p b => some b | _ => none

def builtin : String → Prim
  | "Int.tdiv" => .number .tdiv | "Int.tmod" => .number .tmod | "Makoto.pow2" => .power
  | "Makoto.band" => .word .band | "Makoto.bor" => .word .bor | "Makoto.bxor" => .word .bxor
  | "decide" | "Makoto.toBool" => .decide | "Makoto.Seq.len" => .length | "Makoto.Seq.get" => .get
  | "Makoto.Seq.update" => .update | "Makoto.Seq.subrange" => .subrange
  | "Makoto.Seq.push" => .push | "Makoto.Seq.concat" => .concat | "List.replicate" => .replicate
  | _ => .reject

def combine (a : Algebra M) (op : Infix) (x y : V) : M V :=
  let rel := fun u v => a.primitive .less [u,v]
  let invert := fun v => a.bind v (fun z => a.primitive .not [z])
  match op with
  | .add => a.primitive (.number .add) [x,y] | .sub => a.primitive (.number .sub) [x,y]
  | .mul => a.primitive (.number .mul) [x,y] | .div => a.primitive (.number .div) [x,y]
  | .mod => a.primitive (.number .mod) [x,y] | .eq => a.primitive .eq [x,y]
  | .ne => invert (a.primitive .eq [x,y])
  | .lt => rel x y | .le => invert (rel y x) | .gt => rel y x | .ge => invert (rel x y)
  | .and => a.primitive .conjunction [x,y] | .or => a.primitive .disjunction [x,y]
  | .imp => a.primitive .implies [x,y] | .iff => a.primitive .equiv [x,y]

def early : Infix → V → Option V
  | op,.p b => (short op b).map V.p | _,_ => none

def unary (a : Algebra M) : Unary → V → M V
  | .neg,v => a.primitive (.number .sub) [.z 0,v]
  | .notP,v => a.primitive .not [v] | .notB,.b b => a.pure (.b (!b))
  | .notB,_ => a.stop

def walk (scope : Form → Env → Env) (a : Algebra M) : Nat → Raw → Env → M V
  | 0,_,_ => a.stop
  | f+1,t,ρ =>
    match t with
    | .var i => fromOption a (ρ i)
    | .int z => if -(2^127)≤z ∧ z<2^127 then a.pure (.z z) else a.stop
    | .nat n => if 0≤n ∧ n<2^32 then a.pure (.n n.toNat) else a.stop
    | .prop v => a.pure (.p v) | .bool v => a.pure (.b v) | .unit => a.pure .unitValue
    | .const _ | .unsupported => a.stop
    | .unary op x => a.bind (walk scope a f x ρ) (unary a op)
    | .infixOp op x y => a.bind (walk scope a f x ρ) (fun u =>
      match early op u with
      | some v => a.pure v
      | none => a.bind (walk scope a f y ρ) (fun v => combine a op u v))
    | .letE i k x y => a.bind (walk scope a f x ρ) (fun v =>
      if carrier v=some k ∧ (ρ i).isNone then walk scope a f y (assign ρ i v) else a.stop)
    | .ite form c x y => a.bind (walk scope a f c ρ) (fun v =>
      match trueOf v with
      | none => a.stop
      | some b => a.bind (walk scope a f (if b then x else y) (scope form ρ)) (fun z =>
          if form.annotation.any (fun k => carrier z != some k) then a.stop else a.pure z))
    | .app fn xs => a.bind (visitArgs a (fun x => walk scope a f x ρ) xs) (fun vs =>
      match fn with | .const name => a.primitive (builtin name) vs | _ => a.stop)
    | .list k xs =>
      if k=.integer ∧ xs.length≤4096 then
        a.bind (visitArgs a (fun x => walk scope a f x ρ) xs) (a.primitive .list)
      else a.stop

/-- Ukehi erases dependent witnesses from the data environment. -/
abbrev machine (a : Algebra M) := walk (fun _ ρ => ρ) a

structure Hom (a : Algebra M) (b : Algebra N) (h : {α : Type} → M α → N α) : Prop where
  pure : ∀ {α : Type} (v : α), h (a.pure v)=b.pure v
  stop : ∀ {α : Type}, h (a.stop (α := α))=b.stop
  bind : ∀ {α β : Type} (x : M α) (k : α → M β), h (a.bind x k)=b.bind (h x) (fun v => h (k v))
  primitive : ∀ op args, h (a.primitive op args)=b.primitive op args

variable {M : Type → Type u} {N : Type → Type v} {a : Algebra M} {b : Algebra N}

private theorem combine_map (h : {α : Type} → M α → N α) (map : Hom a b h) (op : Infix) (x y : V) :
    h (combine a op x y)=combine b op x y := by
  cases op <;> simp [combine,map.bind,map.primitive]

private theorem unary_map (h : {α : Type} → M α → N α) (map : Hom a b h) (op : Unary) (x : V) :
    h (unary a op x)=unary b op x := by cases op <;> cases x <;> simp [unary,map.primitive,map.pure,map.stop]

private theorem args_map (h : {α : Type} → M α → N α) (map : Hom a b h) (fa : Raw → M V) (fb : Raw → N V)
    (each : ∀ x, h (fa x)=fb x) (xs : List Raw) : h (visitArgs a fa xs)=visitArgs b fb xs := by
  induction xs with
  | nil => exact map.pure _
  | cons x xs ih => simp [visitArgs,map.bind,map.pure,each,ih]

theorem constructor_transfer (h : {α : Type} → M α → N α) (map : Hom a b h) (f : Nat) (t : Raw) (ρ : Env) :
    h (machine a f t ρ)=machine b f t ρ := by
  induction f generalizing t ρ with
  | zero => exact map.stop
  | succ f ih =>
    cases t with
    | var i => cases eqn : ρ i <;> simp [machine,walk,fromOption,eqn,map.pure,map.stop]
    | int z | nat z => simp only [machine,walk]; split <;> first | exact map.stop | exact map.pure _
    | prop | bool | unit => exact map.pure _
    | const | unsupported => exact map.stop
    | unary op x => simp [machine,walk,map.bind,ih,unary_map h map]
    | infixOp op x y =>
      simp only [machine,walk,map.bind,ih]
      congr 1; funext v
      cases eqn : early op v <;> simp [map.pure,map.bind,ih,combine_map h map]
    | letE i k x y =>
      simp only [machine,walk,map.bind,ih]
      congr 1; funext v
      split <;> first | exact ih _ _ | exact map.stop
    | ite form c x y =>
      simp only [machine,walk,map.bind,ih]
      congr 1; funext z
      cases eqn : trueOf z with
      | none => exact map.stop
      | some test =>
        simp only [map.bind,ih]
        congr 1; funext value
        split <;> first | exact map.stop | exact map.pure _
    | app fn xs =>
      simp only [machine,walk,map.bind,args_map h map _ _ (fun x => ih x ρ)]
      congr 1; funext vs
      cases fn <;> first | exact map.stop | exact map.primitive _ _
    | list k xs =>
      simp only [machine,walk]; split
      · simp [map.bind,args_map h map _ _ (fun x => ih x ρ),map.primitive]
      · exact map.stop

end NativeProof.RawGround
