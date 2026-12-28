import StatsConsumerBind

/-! Reading a bound refined object through a declared field or by moving
    the whole object out to its base type. Only the resulting unrefined
    slot becomes available to the ordinary symbolic continuation. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Consumer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000

inductive Read where
  | base | first | second
  deriving DecidableEq

namespace Read

variable (c : StatsConstructor.Plan)

def op : Read → Rvalue
  | .base => .Coerce (.Move 1)
  | .first => .Load ⟨1,[.Field 0]⟩
  | .second => .Load ⟨1,[.Field 1]⟩

def ty : Read → Ty
  | .base => .Struct c.layout.base
  | .first | .second => .Int c.layout.word

def term : Read → Term
  | .base => c.made
  | .first => .int c.first
  | .second => .int c.second

def value : Read → Value
  | .base => c.result
  | .first => number c.first c.layout.word
  | .second => number c.second c.layout.word

def remaining : Read → Value
  | .base => empty
  | .first | .second => c.result

def slots (k : Read) (xs : List Value) := empty :: k.remaining c :: k.value c :: xs

theorem produced (f : Func) (s : Store) (k : Read) (xs : List Value)
    (same : s.locals = empty :: c.result :: empty :: xs) :
    ∃ t, Calls.inside f s (.Let 2 k.op) = .ok {data := t} ∧ t.locals = k.slots c xs := by
  let u := {s with locals := empty :: empty :: empty :: xs, tickets := s.tickets.filter (·.dst != 1)}
  let r := match k with
    | .base => u
    | _ => s
  refine ⟨{r with locals := k.slots c xs, tickets := r.tickets.filter (·.dst != 2)},?_,rfl⟩
  cases k
  · simp only [op,Calls.inside,perform,compute,bindOk,mustOk,pureOk,Prod.exists]
    refine ⟨c.result,u,?_,_,?_,rfl⟩
    all_goals simp [readOperand,load,assign,locate,get,resolve,patch,guard,u,r,Store.replace,
      StatsConstructor.Plan.result,StatsRefinement.value,empty,number,Value.owners,Kind.owns,Value.live,Value.every,
      filled,same,slots,remaining,value]
  all_goals
    simp [op,Calls.inside,perform,compute,bindOk,mustOk,require,assign,load,locate,get,resolve,
      patch,guard,r,Store.replace,StatsConstructor.Plan.result,StatsRefinement.value,empty,number,
      Value.owners,Kind.owns,Value.live,Value.every,filled,same,slots,remaining,value]
    rfl

variable {c} {p : Program} [Meaning] {g : Func}

theorem represented (ρ : Valuation) (ok : StatsConstructor.plan p g = some c) (k : Read) :
    Fit p true (k.ty c) ((k.term c).val p ρ) ∧ Sees ((k.term c).val p ρ) (k.value c) := by
  have ck := StatsConstructor.checked ok
  cases k with
  | first => exact ⟨.int (fun _ => ck.left),.node rfl rfl (by simp)⟩
  | second => exact ⟨.int (fun _ => ck.right),.node rfl rfl (by simp)⟩
  | base =>
    refine ⟨?_,StatsRefinement.seenValue ..⟩
    change Fit p true (.Struct c.layout.base) (StatsConstructor.imageOf c)
    obtain ⟨_,⟨d,a,b,dd,fs⟩,_⟩ := StatsRefinement.declared ck.recognized
    refine .record dd (by simp [fs]) ?_
    intro j x field arg decl
    rw [fs] at decl
    match j with
    | 0 => cases arg; cases decl; exact .int (fun _ => ck.left)
    | 1 => cases arg; cases decl; exact .int (fun _ => ck.right)
    | j+2 => simp at arg

end Read

structure Viewpoint where
  read : Read
  site : Nat
  rest : Block
  remaining : Nat

def choose : Rvalue → Option Read
  | .Coerce (.Move 1) => some .base
  | .Load ⟨1,[.Field 0]⟩ => some .first
  | .Load ⟨1,[.Field 1]⟩ => some .second
  | _ => none

def viewpoint (h : Prefix) : Option Viewpoint := do
  let ⟨.Let 2 rv,j,_⟩ :: tail := h.rest | none
  let d :: ds := h.extra | none
  let k ← choose rv
  guard (d.ty = k.ty h.build ∧ d.ghost = false)
  return ⟨k,j,tail,ds.length⟩

def state (h : Prefix) (v : Viewpoint) : Sym :=
  {cur := none :: none :: some (v.read.term h.build) :: List.replicate v.remaining none}

variable {p : Program} {f : Func} {h : Prefix} {v : Viewpoint} {s : Store}

theorem shape (known : viewpoint h = some v) :
    (∃ sp, h.rest = ⟨.Let 2 v.read.op,v.site,sp⟩ :: v.rest) ∧
    ∃ d ds, h.extra = d :: ds ∧ d.ty = v.read.ty h.build ∧ v.remaining = ds.length := by
  unfold viewpoint at known
  split at known <;> try contradiction
  rename_i rv j sp tail code
  split at known <;> try contradiction
  rename_i d ds slots
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at known
  obtain ⟨k,selected,_,⟨ty,_⟩,rfl⟩ := known
  refine ⟨⟨sp,?_⟩,d,ds,slots,ty,rfl⟩
  change h.rest = ⟨.Let 2 k.op,j,sp⟩ :: tail
  rw [code]
  unfold choose at selected
  split at selected <;> cases selected <;> rfl

variable [Meaning]

theorem current (ok : inspect p f = some h) (known : viewpoint h = some v)
    (here : s.locals = v.read.slots h.build (List.replicate v.remaining empty))
    (typed' : typed p f s = true) :
    Holds p f (fun _ => 0) (seed p []) (state h v) s := by
  have ck := checked ok
  obtain ⟨a,b,locals,_⟩ := ck.slots
  obtain ⟨_,d,ds,more,ty,_⟩ := shape known
  rw [more] at locals
  have atSlot : ∀ (i : Nat) t, ((state h v).cur[i]?).join = some t →
      i = 2 ∧ t = v.read.term h.build := by
    intro i t at'
    match i with
    | 0 | 1 => simp [state] at at'
    | 2 => simp [state] at at'; exact ⟨rfl,at'.symm⟩
    | i+3 =>
      simp [state,List.getElem?_replicate] at at'
      split at at' <;> contradiction
  have rep := Read.represented (seed p []) ck.read v.read
  refine ⟨seeded,by simp [state],?_,typed',?_⟩
  · intro i t hit
    obtain ⟨rfl,rfl⟩ := atSlot i t hit
    exact ⟨d,_,by simp [locals],by rw [here]; rfl,ty.symm ▸ rep.1,rep.2⟩
  · intro i t d' ty' hit decl slice
    obtain ⟨rfl,rfl⟩ := atSlot i t hit
    simp [locals] at decl
    subst d'
    rw [ty] at slice
    cases eq : v.read <;> simp [eq,Read.ty] at slice

theorem readStep {Q : Store → Value → Prop} (L : Logic p f Q) {code : Block}
    (ok : inspect p f = some h) (known : viewpoint h = some v)
    (valid : StatsConstructor.AllValid p h.build.questions) (body : f.body = some code)
    (within : ∀ i ∈ calleesIn code, L.may i)
    (later : ∀ w, machine.rest w = v.rest → (∀ i ∈ calleesIn v.rest, L.may i) →
      ∀ u, Holds p f (fun _ => 0) (seed p []) (state h v) u → ∀ n, L.Go n [.block w] u) :
    ∀ n, L.Go n [.block (machine.start code)] (loaded f []) := by
  refine binding L ok valid body within ?_
  intro w tail may _ u here _ n
  obtain ⟨⟨sp,code'⟩,d,ds,more,_,len⟩ := shape known
  obtain ⟨next,fetch,rest⟩ := viewed (tail.trans code')
  have permits : ∀ i ∈ calleesIn v.rest, L.may i :=
    fun i m => may i (by simp [code',calleesIn,callees,m])
  obtain ⟨t,ran,after⟩ := Read.produced h.build f u v.read (List.replicate v.remaining empty)
    (by rw [here,prefixSlots,more,len]; rfl)
  refine instruct fetch (by simp) (by simp [ran]) ?_
    (by rintro d z done' eq; rw [ran] at done'; cases done'; cases eq)
  intro d done' _ typed'
  rw [ran] at done'
  cases done'
  exact ⟨[.block next],rfl,fun m _ => later _ rest permits t (current ok known after typed') m⟩

end Makoto.S1.Raw.Full.Goal.Package.Consumer
