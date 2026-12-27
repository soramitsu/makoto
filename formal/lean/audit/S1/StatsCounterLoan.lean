import StatsCounterSpec

/-! Transport a pair through an exclusive argument and two literal value
    arguments. The target may occupy any root local in the calling frame.
    All other locals survive delivery and the borrowed value returns with
    the exact counter values and a genuine refinement. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Counter
open Schema
open StatsRefinement (Layout maximum)
set_option autoImplicit false
set_option maxHeartbeats 6000000

def actual (l : Layout) (k : Nat) (a b : String) : List Arg :=
  [.Mut ⟨k,[]⟩,.Value (.Const (.Int a l.word)),.Value (.Const (.Int b l.word))]

def targets (k : Nat) : Calls.Targets := [(0,some ⟨k,[]⟩)]

def increased (l : Layout) (r a : Int) := min (r+a) (maximum l)

def updated (l : Layout) (r s a b : Int) : Value :=
  let x := increased l r a
  StatsRefinement.value l x (min (s+b) x)

variable {p : Program} {i j k : Nat} {l : Layout} {g f : Func} {t u d : Store}
variable {r s a b : Int} {m n : String} {v : Value}

theorem sent (recog : StatsRefinement.recognize p i = some l) (known : declared l i g = true)
    (old : d.locals[k]? = some (StatsRefinement.value l r s))
    (left : StatsConstructor.literal l.word m = some a) (right : StatsConstructor.literal l.word n = some b) :
    ∃ t, Calls.lend p (Calls.elems p g) d 0 g.params (actual l k m n) =
      some (args l r s a b,[],targets k,t) ∧ t.locals = d.locals.set k empty := by
  have ck := parts known
  obtain ⟨e,_,_,_,slots,ty,_⟩ := ck.slots
  have elem : Calls.elems p g 0 = false := by
    obtain ⟨_,_,q,found,base,_⟩ := StatsRefinement.declared recog
    simp [Calls.elems,slots,ty,Calls.slices,found,base]
  have lt := (List.getElem?_eq_some_iff.mp old).choose
  let tmp : Store := {d with locals := d.locals.set k empty, tickets := d.tickets.filter (·.dst != k)}
  have out : take d ⟨k,[]⟩ false = some (StatsRefinement.value l r s,tmp) := by
    simp only [take,Full.partly,Full.cut,locate,old]
    simp [get,resolve,patch,Store.replace,lt,tmp,
      StatsRefinement.value,number,Value.live,Value.every,filled,guard]
  refine ⟨tmp,?_,rfl⟩
  simp [ck.params,params,actual,Calls.lend,Calls.pass,elem,out,readOperand,
    (StatsConstructor.literal_ok left).2.2,(StatsConstructor.literal_ok right).2.2,args,targets]

theorem restored {x y : Int} (lt : k < d.locals.length) (blank : t.locals = d.locals.set k empty)
    (post : slot u 0 = StatsRefinement.value l x y)
    {w : Store} (back : Delivered (targets k) t u none v w) :
    w.locals = d.locals.set k (StatsRefinement.value l x y) := by
  obtain ⟨views,mid,restored,same⟩ := back
  let after := StatsRefinement.value l x y
  have emptyAt : t.locals[k]? = some empty := by simp [blank,lt]
  have returned : give t ⟨k,[]⟩ after =
      some {t with locals := d.locals.set k after, tickets := t.tickets.filter (·.dst != k)} := by
    simp only [give,rowAt,Full.cut,assign,locate,emptyAt]
    simp [get,resolve,empty,Value.kind,Kind.row,patch,
      Store.replace,guard,Value.owners,Kind.owns,Value.live,Value.every,filled,after,
      StatsRefinement.value,number,blank,lt]
    rfl
  change slot u 0 = after at post
  simp [targets,Calls.restore,post,returned,guard] at restored
  split at restored
  · contradiction
  cases restored
  exact same

variable [Meaning]

theorem postcondition (recog : StatsRefinement.recognize p i = some l) (known : declared l i g = true)
    (whole : Complete p g u) (promise : Promises p g (args l r s a b) u v) :
    slot u 0 = updated l r s a b ∧ StatsRefinement.Valid p i (updated l r s a b) := by
  have ck := parts known
  obtain ⟨e,_,_,_,slots,ty,_⟩ := ck.slots
  have typed := whole 0 e (by rw [exclusive,ck.params]; rfl) (by rw [slots]; rfl)
  rw [ty] at typed
  obtain ⟨x,y,root,rngX,rngY⟩ := (StatsRefinement.typed_iff recog).mp typed
  obtain ⟨rx,le,sy⟩ := (promises known root).mp promise
  have good := (StatsRefinement.pair_iff (r := x) (s := y) recog).mpr ⟨rngX,rngY,le⟩
  subst y x
  exact ⟨root,good⟩

/-- Frame rule for a call with exclusive root `k`. The input must itself
    satisfy the decoded ordering. The received postcondition identifies
    both fields and establishes order on the restored object. -/
theorem exchange {Q : Store → Value → Prop} (L : Logic p f Q)
    {w next : Window} {site fuel : Nat} {sp : Span}
    (found : machine.fetch w = some (⟨.Call none (.Fn j) (actual l k m n) [],site,sp⟩,next))
    (index : p.fns[j]? = some g) (may : L.may j) (diff : g ≠ f)
    (recog : StatsRefinement.recognize p i = some l) (known : declared l i g = true)
    (old : d.locals[k]? = some (StatsRefinement.value l r s))
    (valid : StatsRefinement.Valid p i (StatsRefinement.value l r s))
    (left : StatsConstructor.literal l.word m = some a) (right : StatsConstructor.literal l.word n = some b)
    (later : ∀ t, t.locals = d.locals.set k (updated l r s a b) →
      StatsRefinement.Valid p i (updated l r s a b) →
      r ≤ increased l r a → s ≤ min (s+b) (increased l r a) → typed p f t = true →
      ∀ n, L.Go n [.block next] t) :
    L.Go fuel [.block w] d := by
  have ck := parts known
  obtain ⟨tmp,borrowed,blank⟩ := sent recog known old left right
  intro state stack
  refine L.call stack found index ck.body may ?_
  intro vs looks back t got
  rw [borrowed] at got
  cases got
  refine ⟨requires known,fun _ => ⟨ck.ends,fun eq => (diff eq).elim⟩,?_⟩
  intro v u out _ whole _ confirmed delivered typed' n' state' _ stack'
  obtain ⟨root,order⟩ := postcondition recog known whole confirmed
  have restoredSlots := restored (List.getElem?_eq_some_iff.mp old).choose blank root delivered
  obtain ⟨within,_,le⟩ := (StatsRefinement.pair_iff recog).mp valid
  have lim := (StatsRefinement.range recog).mp within
  have add := (StatsRefinement.range recog).mp (StatsConstructor.literal_ok left).2.1
  have inc := (StatsRefinement.range recog).mp (StatsConstructor.literal_ok right).2.1
  exact later out restoredSlots order (by unfold increased; omega) (by unfold increased; omega) typed' n' state' stack'

end Makoto.S1.Raw.Full.Goal.Package.Counter
