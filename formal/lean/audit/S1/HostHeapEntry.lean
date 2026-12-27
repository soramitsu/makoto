import HostHeapProof

/-! Derive the typed entry from the function in the decoded program.
    The request contains no proposed oracle or host replies. -/
namespace Makoto.S1.HostReserve.VC
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}

structure Input where
  fid : Nat
  args : List Raw.Full.Value
  budget : Raw.Budget
  fuel : Nat
  next : Nat
  world : Effects.World
  input : Calls.Oracle := Calls.noInput

def actual (a : Input) (o : Oracle) (rs : Machine.Tape obs) : HostBox.Request obs :=
  ⟨a.fid,a.args,a.budget,a.fuel,o,a.next,rs,a.world,a.input⟩

def boot (a : Input) (f : Func) (store : Store) : State :=
  let m := Calls.boot f a.fid store a.budget a.input
  ⟨m,a.world,a.next,List.range' ((visible m).foldr Nat.max 0 + 1) a.fuel⟩

abbrev Contract := Schema.Program → Func → Goal Raw.Window

def conditions (p : Schema.Program) (a : Input) (obs : Obs) (limit : Bool) (post : Contract) : Prop :=
  0 < a.budget.depth ∧ ∃ f c store,
    p.fns[a.fid]? = some f ∧ Raw.beginAt Raw.machine p a.fid = some c ∧
    Calls.prepare p f a.args = some store ∧
    generate Raw.machine p f obs a.budget limit (post p f) a.fuel c (boot a f store)

def satisfies (p : Schema.Program) (a : Input) (obs : Obs) (limit : Bool) (post : Contract) : Prop :=
  0 < a.budget.depth ∧ ∃ f c store,
    p.fns[a.fid]? = some f ∧ Raw.beginAt Raw.machine p a.fid = some c ∧
    Calls.prepare p f a.args = some store ∧
    ∀ o, ∀ rs : Machine.Tape obs,
      let req := actual a o rs
      match HostReserve.enter p req with
      | .rejected why .. => why = .limit ∧ limit = true
      | .success out =>
        Raw.Full.Correct Raw.machine (engine obs o) p f a.budget c (start req f store) out ∧
        post p f out.state (snapshot out.memory) out.value ∧
        a.next ≤ out.memory.next ∧ (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
        ∃ issued, (boot a f store).stock = issued ++ out.memory.stock ∧
          BoxOracle.grants o out.memory.next = BoxOracle.grants o a.next + issued.length ∧
          (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
            (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued)

variable {a : Input} {post : Contract} {limit : Bool} {bs : List UInt8}

theorem functionIff :
    conditions p a obs limit post ↔ satisfies p a obs limit post := by
  constructor
  · rintro ⟨depth,f,c,store,idx,first,prepared,ok⟩
    refine ⟨depth,f,c,store,idx,first,prepared,fun o rs => ?_⟩
    have good := every.mp ok o rs
    let req := actual a o rs
    let m := start req f store
    have ran : HostReserve.enter p req =
        drive Raw.machine (engine obs o) p f a.budget a.fuel c m := by
      simp [req,enter,actual,Nat.ne_of_gt depth,idx,first,prepared,m]
    dsimp only
    rw [ran]
    change accept limit (post p f) (drive Raw.machine (engine obs o) p f a.budget a.fuel c m) at good
    cases result : drive Raw.machine (engine obs o) p f a.budget a.fuel c m with
    | rejected => rw [result] at good; exact good
    | success out =>
      rw [result] at good
      have init := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) prepared
      have distinct : ((engine obs o).books m).Nodup :=
        HostBox.fresh (m := (attach (boot a f store) rs).host)
          (by change (Calls.engine.books (Calls.boot f a.fid store a.budget a.input)).Nodup
              rw [init.1]; exact init.2) o a.next a.fuel
      obtain ⟨le,unique,issued,stock,grants,perm⟩ := HostReserve.owners distinct result
      refine ⟨HostReserve.correct distinct result,good,le,unique,issued,stock,grants,?_⟩
      rw [← init.1]
      exact perm
  · rintro ⟨depth,f,c,store,idx,first,prepared,ok⟩
    refine ⟨depth,f,c,store,idx,first,prepared,every.mpr (fun o rs => ?_)⟩
    specialize ok o rs
    simp only [enter,actual,Nat.ne_of_gt depth,ite_false,idx,first,prepared] at ok
    change accept limit (post p f)
      (drive Raw.machine (engine obs o) p f a.budget a.fuel c (start (actual a o rs) f store))
    cases result : drive Raw.machine (engine obs o) p f a.budget a.fuel c (start (actual a o rs) f store) with
    | rejected => simp only [actual] at result; rw [result] at ok; exact ok
    | success => simp only [actual] at result; rw [result] at ok; exact ok.2.1

theorem fromBytes (read : Raw.decodeAll bs = some p) (ok : conditions p a obs limit post) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ satisfies p a obs limit post :=
  ⟨Raw.uniqueAt read,functionIff.mp ok⟩

#print axioms functionIff
#print axioms fromBytes
end Makoto.S1.HostReserve.VC
