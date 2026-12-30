import ValidatorBridgeJoinOrdered

/-! Initial state and complete ordered statement observations. Match
    the live state fields and ghost prefix at each position. A missing
    successor is recorded only when both runs have no successor. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Nested
open Schema Raw Raw.Full Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def remember (gs : List Nat) : StmtKind → List Nat
  | .Ghost (.Let dst _) => dst :: gs
  | _ => gs

structure Fields (p : Schema.Program) (f : Func) (gs : List Nat) (x y : St) (v : Flow.Init) : Prop where
  matchesAt : Observation.state p f gs x y = some v
  equivalent : ∀ t, Models p f x t ↔ Models p f y t
  whole : v.whole = (Observation.ghostBits f gs y).whole
  maybe : v.maybe = (Observation.ghostBits f gs y).maybe
  holes : v.holes = x.holes
  variants : v.variants = x.facts
  lengths : v.lengths = Observation.lengths p f x

inductive Tracks (p : Schema.Program) (f : Func) :
    List Nat → List Row → List Row → List Event → Prop where
  | done {gs} : Tracks p f gs [] [] []
  | absent {gs d i k l xs ys es} (rest : Tracks p f (remember gs k) xs ys es) :
      Tracks p f gs ((d,i,k,none)::xs) ((d,i,l,none)::ys) (((d,i),none)::es)
  | live {gs d i k l x y v xs ys es} (here : Fields p f (remember gs k) x y v)
      (rest : Tracks p f (remember gs k) xs ys es) :
      Tracks p f gs ((d,i,k,some x)::xs) ((d,i,l,some y)::ys) (((d,i),some v)::es)

variable {p : Schema.Program} {f : Func} {a b : Action} {n : Nat} {code : Block}
    {gs : List Nat} {x y : St} {v : Flow.Init} {xs ys : List Row} {es : List Event}

theorem fields (ok : Observation.state p f gs x y = some v) : Fields p f gs x y v := by
  obtain ⟨same,whole,maybe,holes,variants,lengths⟩ := Observation.recorded ok
  exact ⟨ok,same,whole,maybe,holes,variants,lengths⟩

theorem tracked (ids : es.map Prod.fst = xs.map key) (keys : xs.map key = ys.map key)
    (log : Observation.history p f gs (xs.map exitRow) (ys.map exitRow) = some (es.map Prod.snd)) :
    Tracks p f gs xs ys es := by
  induction xs generalizing gs ys es with
  | nil =>
    simp only [List.map_nil,List.map_eq_nil_iff,eq_comm (a := [])] at ids keys
    subst es ys
    exact .done
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases es with
      | nil => contradiction
      | cons e es =>
        obtain ⟨d,i,k,u⟩ := x
        obtain ⟨d',i',l,w⟩ := y
        obtain ⟨j,v⟩ := e
        simp only [List.map_cons,key,List.cons.injEq,Prod.mk.injEq] at ids keys
        obtain ⟨rfl,ids⟩ := ids
        obtain ⟨⟨rfl,rfl⟩,keys⟩ := keys
        simp only [List.map_cons,exitRow,Observation.history,Option.bind_eq_bind,
          Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,List.cons.injEq] at log
        obtain ⟨_,pair,_,tail,rfl,rfl⟩ := log
        have rows : Tracks p f (remember gs k) xs ys es := ih ids keys tail
        cases u <;> cases w <;> try contradiction
        · cases pair
          exact .absent rows
        simp only [Observation.pair,Option.map_eq_some_iff] at pair
        obtain ⟨_,ok,rfl⟩ := pair
        exact .live (fields ok) rows

def report (p : Schema.Program) (f : Func) (a b : Action) (n : Nat) (code : Block) :
    Option (Flow.Init × List Event) := do
  let start ← Observation.state p f [] (Static.begin f) (Static.begin f)
  let events ← collect p f a b n code
  return (start,events)

theorem ordered (ok : report p f a b n code = some (v,es)) :
    Fields p f [] (Static.begin f) (Static.begin f) v ∧
    ((es.filter fun e => e.1.1 == 0).map fun e => e.1.2) = code.map (·.site) ∧
    ∃ xs ys, (trace p f a n 0 code (Static.begin f)).run = some (⟨none,[]⟩,xs) ∧
      (trace p f b n 0 code (Static.begin f)).run = some (⟨none,[]⟩,ys) ∧
      Tracks p f [] xs ys es := by
  simp only [report,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,start,_,full,rfl,rfl⟩ := ok
  obtain ⟨_,_,us,vs,u,w,ids,keys,log⟩ := recorded full
  refine ⟨fields start,?_,us,vs,u,w,tracked ids keys log⟩
  have same := congrArg (fun ks => (ks.filter fun k => k.1 == 0).map Prod.snd) ids
  simp only [List.filter_map,List.map_map,Function.comp_def,key] at same
  exact same.trans (aligned u).1

#print axioms tracked
#print axioms ordered
end Makoto.S1.ValidatorBridge.Flow.Joins.Nested
