import ValidatorBridgeJoinReport

/-! Removing deeper exits also recovers the earlier projected outer
    reports when no removed statement adds a ghost local. Without this
    condition the two histories can mark different ghost sequences. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Nested
open Schema Raw Raw.Full Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def keep (row : Row) : Bool := row.1 == 0 || (remember [] row.2.2.1).isEmpty

def plain (p : Schema.Program) (f : Func) (a : Action) (n : Nat) (code : Block) : Bool :=
  (trace p f a n 0 code (Static.begin f)).run.any fun r => r.2.all keep

def outerRows (es : List Event) := (es.filter fun e => e.1.1 == 0).map Prod.snd

variable {p : Schema.Program} {f : Func} {a b : Action} {n : Nat} {code : Block}
    {gs : List Nat} {v : Flow.Init} {xs ys : List Row} {es : List Event}

/-- Share the unmarked trace between the projection check and the
    report. The marked trace is still an independent second walk. -/
def review (p : Schema.Program) (f : Func) (a b : Action) (n : Nat) (code : Block) :
    Option (Flow.Init × List Event) :=
  let s := Static.begin f
  let raw := (trace p f a n 0 code s).run
  if raw.any (fun r => r.2.all keep) then do
    let start ← Observation.state p f [] s s
    let events ← (do
      let (x,rows) ← raw
      guard (x.next.isNone && x.exits.isEmpty)
      let (y,shadow) ← (trace p f b n 0 code s).run
      guard (y.next.isNone && y.exits.isEmpty)
      guard (rows.map key = shadow.map key)
      let data ← Observation.history p f [] (rows.map exitRow) (shadow.map exitRow)
      return (rows.map key).zip data : Option (List Event))
    return (start,events)
  else none

theorem reviewed : review p f a b n code = some (v,es) ↔
    report p f a b n code = some (v,es) ∧ plain p f a n code = true := by
  have same : review p f a b n code = if plain p f a n code then report p f a b n code
      else none := rfl
  rw [same]
  split <;> simp_all

theorem retained {k : StmtKind} (ok : (remember [] k).isEmpty = true) :
    remember gs k = gs := by
  unfold remember at *
  split at ok <;> first | contradiction | rfl

theorem filtered (h : Tracks p f gs xs ys es) (ok : xs.all keep = true) :
    Observation.history p f gs ((level 0 xs).map exitRow) ((level 0 ys).map exitRow) =
      some (outerRows es) := by
  induction h with
  | done => rfl
  | @absent gs d i k l xs ys es rest ih =>
    rw [List.all_cons] at ok
    obtain ⟨hd,tail⟩ := Bool.and_eq_true_iff.mp ok
    specialize ih tail
    cases d
    · simp only [level,outerRows] at ih
      simp only [outerRows,level,List.filter_cons,beq_self_eq_true,if_true,List.map_cons,exitRow,
        Observation.history,Observation.pair,Option.bind_eq_bind,Option.bind_some]
      erw [ih]
      rfl
    · have same : remember gs k = gs := retained (by simpa [keep] using hd)
      rw [same] at ih
      exact ih
  | @live gs d i k l x y v xs ys es here rest ih =>
    rw [List.all_cons] at ok
    obtain ⟨hd,tail⟩ := Bool.and_eq_true_iff.mp ok
    specialize ih tail
    cases d
    · simp only [level,outerRows] at ih
      simp only [outerRows,level,List.filter_cons,beq_self_eq_true,if_true,List.map_cons,exitRow,
        Observation.history,Observation.pair,Option.bind_eq_bind]
      erw [ih,here.matchesAt]
      rfl
    · have same : remember gs k = gs := retained (by simpa [keep] using hd)
      rw [same] at ih
      exact ih

theorem recovered (ok : review p f a b n code = some (v,es)) :
    Observation.state p f [] (Static.begin f) (Static.begin f) = some v ∧
    ∃ us vs, Observation.traceWith (route p f a) n code (Static.begin f) = some (⟨none,[]⟩,us) ∧
      Observation.traceWith (route p f b) n code (Static.begin f) = some (⟨none,[]⟩,vs) ∧
      Observation.history p f [] us vs = some (outerRows es) := by
  obtain ⟨full,simple⟩ := reviewed.mp ok
  obtain ⟨start,_,xs,ys,u,w,rows⟩ := ordered full
  simp only [plain,u,Option.any_some] at simple
  exact ⟨start.matchesAt,_,_,(aligned u).2,(aligned w).2,filtered rows simple⟩

theorem ordinaryRows {r : Route} (decl : Calls.declared p f = true)
    (ok : review p f (r.action p f) (marked p f r) n code = some (v,es)) :
    Observation.collect p f r n code = some (some v :: outerRows es) := by
  obtain ⟨start,xs,ys,u,w,hist⟩ := recovered ok
  change Observation.traceWith (visit p f r) n code (Static.begin f) = _ at u
  change Observation.traceWith (Observation.observe p f r) n code (Static.begin f) = _ at w
  simp [Observation.collect,decl,guard,start,u,w,hist]

theorem serviceRows (ok : review p f (Service.externals p f false) (Service.externals p f true)
      n code = some (v,es)) :
    Service.scan p f n code = some (some v :: outerRows es) := by
  obtain ⟨start,xs,ys,u,w,hist⟩ := recovered ok
  change Observation.traceWith (Service.via p f false) n code (Static.begin f) = _ at u
  change Observation.traceWith (Service.via p f true) n code (Static.begin f) = _ at w
  simp [Service.scan,guard,start,u,w,hist]

#print axioms reviewed
#print axioms filtered
#print axioms ordinaryRows
#print axioms serviceRows
end Makoto.S1.ValidatorBridge.Flow.Joins.Nested
