import HostSendTerms

/-! The binders give the report its actual number and types of fields.
    The arithmetic below uses the signed reply bound, both branch tests
    and the exact sequence of record updates. -/
namespace Makoto.S1.HostLive.StaticFlow.SendRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

variable {p : Schema.Program} [Meaning] {x : Layout} {ρ : Valuation} {g : Obligation}

def Known (p : Schema.Program) (ρ : Valuation) (x : Layout) : Prop :=
  ∃ n c a s, (x.u 3).val p ρ = .int n ∧
    (x.r 2).val p ρ = .node .record [.int c,a,s]

omit [Meaning] in
private theorem carrier {ty : Schema.Ty} {id : Nat}
    (fit : ∀ v ∈ g.binders, Fit p false v.ty (ρ v.name))
    (inside : Name.free id ty ∈ g.binders.map Var.name) :
    Fit p false ty (ρ (.free id ty)) := by
  obtain ⟨v,mem,eq⟩ := List.mem_map.mp inside
  cases eq
  exact fit _ mem

theorem known (types : shape p x = true) (vars : free x g = true)
    (fit : ∀ v ∈ g.binders, Fit p false v.ty (ρ v.name)) : Known p ρ x := by
  unfold shape at types
  split at types <;> try contradiction
  rename_i d found
  have fields := of_decide_eq_true types
  have len := congrArg List.length fields
  simp only [List.length_map,List.length_cons,List.length_nil] at len
  have head := congrArg (fun xs => xs[0]?) fields
  simp only [List.getElem?_map,List.getElem?_cons_zero] at head
  obtain ⟨f,atHead,first⟩ := Option.map_eq_some_iff.mp head
  obtain ⟨recVar,intVar⟩ := of_decide_eq_true vars
  have numeric := carrier fit intVar
  have record := carrier fit recVar
  unfold Known
  simp only [Layout.u,Layout.r,Term.valVar]
  generalize ρ (.free (x.base+3) (.Int .Usize)) = offset at numeric ⊢
  generalize ρ (.free (x.base+2) (.Struct x.progress)) = report at record ⊢
  cases numeric with
  | int =>
    cases record with
    | record slot size all =>
      rw [found] at slot
      cases slot
      rw [len] at size
      rename_i xs
      obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | tail⟩⟩⟩ := xs <;> simp at size
      have num := all 0 a f rfl atHead
      rw [first] at num
      cases num
      exact ⟨_,_,_,_,rfl,rfl⟩

def Entails (p : Schema.Program) (ρ : Valuation) (group : Group) : Prop :=
  (∀ t ∈ group.1, t.holds p ρ) → ∀ t ∈ group.2, t.holds p ρ

private theorem truth {t flag : Term} (set : (flag.eq (.test false t)).holds p ρ)
    (ok : (flag.eq .yes).holds p ρ) : t.holds p ρ := by
  rw [Term.eq,Term.holdsEq,Term.valTest] at set
  rw [Term.eq,Term.holdsEq,set] at ok
  exact judgedYes.mp ok

private theorem falsity {t flag : Term} (set : (flag.eq (.test false t)).holds p ρ)
    (ok : (flag.eq .no).holds p ρ) : ¬ t.holds p ρ := by
  rw [Term.eq,Term.holdsEq,Term.valTest] at set
  rw [Term.eq,Term.holdsEq,set] at ok
  intro h
  simp [Term.no,judged,h,Image.bool] at ok

theorem init (p : Schema.Program) (ρ : Valuation) (x : Layout) :
    Entails p ρ (initRows x) := by
  unfold Entails
  intro given
  simp only [initRows,initial,List.forall_mem_cons,List.not_mem_nil,false_implies,
    Term.range,Term.holdsAnd,Term.holdsLe,Term.holdsEq,
    Term.le,Term.and,Term.eq,Term.valInt,Image.numInt] at given
  obtain ⟨⟨lo,_⟩,⟨⟨count,ack⟩,last⟩,pos,_⟩ := given
  change 0 ≤ _ at lo
  simp [initRows,invariants,positive,Term.and,Term.eq,Term.le,Term.imp,count,ack,last,pos,lo]

private def Facts (p : Schema.Program) (ρ : Valuation) (ts : List Term) :=
  ∀ t ∈ ts, t.holds p ρ

private theorem append {a b : List Term} :
    Facts p ρ (a ++ b) ↔ Facts p ρ a ∧ Facts p ρ b := by
  simp only [Facts,List.forall_mem_append]

private theorem single {a : Term} {b : List Term} :
    Facts p ρ (a :: b) ↔ a.holds p ρ ∧ Facts p ρ b := by
  simp only [Facts,List.forall_mem_cons]

private theorem nil : Facts p ρ [] := by simp [Facts]

omit [Meaning] in
private theorem lowZero : low .Usize = 0 := by decide

private theorem active (h : Facts p ρ (start x)) :
    0 ≤ ((x.u 3).val p ρ).num ∧ ((x.u 3).val p ρ).num < (x.target.val p ρ).num ∧
    (x.target.val p ρ).num ≤ high .Usize ∧
    (x.field 1 (x.r 2)).val p ρ = (x.u 3).val p ρ ∧
    ((x.field 0 (x.r 2)).val p ρ).num ≤ ((x.u 3).val p ρ).num := by
  simp only [start,guard,append,single,nil,and_true,if_true] at h
  obtain ⟨⟨size,pos,ack,count⟩,set,yes⟩ := h
  have lt := truth set yes
  simp only [Term.range,Term.and,Term.le,Term.eq,Term.lt,Term.holdsEq,Term.holdsAnd,
    Term.holdsLe,Term.holdsLt,Term.valInt,Image.numInt,lowZero] at size pos ack count lt
  exact ⟨pos.1,lt,size.2,ack.2,count⟩

private theorem status {stop : Bool} (h : Facts p ρ (start x))
    (reply : Facts p ρ (replied x stop)) :
    -4095 ≤ ((x.z 8).val p ρ).num ∧
    ((x.z 8).val p ρ).num ≤ (x.target.val p ρ).num - ((x.u 3).val p ρ).num ∧
    (stop = true ↔ ((x.z 8).val p ρ).num ≤ 0) := by
  have lt := (active h).2.1
  simp only [replied,single,nil,and_true] at reply
  obtain ⟨rem,range,copy1,copy2,set,test⟩ := reply
  have eq : stop = true ↔ ((x.z 8).val p ρ).num ≤ 0 := by
    cases stop
    · have no := falsity set test
      simp only [Term.le,Term.holdsLe,Term.valInt,Image.numInt] at no
      simp [no]
    · have yes := truth set test
      simp only [Term.le,Term.holdsLe,Term.valInt,Image.numInt] at yes
      simp [yes]
  refine ⟨?_,?_,eq⟩ <;>
    simp only [Term.eq,Term.le,Term.and,Term.holdsEq,Term.holdsLe,Term.holdsAnd,
      Term.holdsOr,Term.valInt,Image.numInt,minus,Term.valBin,numeric] at rem range copy1 copy2
  all_goals rw [copy2,copy1]; rw [rem,Image.numInt] at range; omega

private theorem report (known : Known p ρ x) (h : Facts p ρ (start x))
    (updates : Facts p ρ (written x)) :
    ∃ n c : Int, (x.u 3).val p ρ = .int n ∧ 0 ≤ c ∧ c ≤ n ∧
      (x.r 12).val p ρ = .node .record [.int (c+1),.int n,(x.z 8).val p ρ] := by
  obtain ⟨n,c,a,s,pos,old⟩ := known
  obtain ⟨_,_,_,ack,upper⟩ := active h
  simp only [written,loaded,append,single,nil,and_true] at updates
  obtain ⟨⟨load,range⟩,add,first,last⟩ := updates
  simp [Layout.field,old,pos] at ack upper
  simp [Term.eq,Layout.field,old] at load
  simp [Term.range,Term.and,Term.le,load,lowZero] at range
  simp [Term.eq,Layout.put,plus,load,numeric] at add first last
  exact ⟨n,c,pos,range.1,upper,by simp [last,first,add,old,ack]⟩

private theorem difference (p : Schema.Program) (ρ : Valuation) (x : Layout) :
    Entails p ρ (start x,[(minus x.target (x.u 3)).range .Usize]) := by
  intro h
  obtain ⟨lo,lt,hi,_⟩ := active (x := x) h
  simp [minus,Term.range,Term.and,Term.le,numeric,lowZero]
  omega

private theorem attempts (p : Schema.Program) (ρ : Valuation) (x : Layout) :
    Entails p ρ (start x ++ loaded x,[(plus (x.u 9) (.int 1)).range .Usize]) := by
  intro h
  obtain ⟨st,rest⟩ := append.mp (show Facts p ρ (start x ++ loaded x) from h)
  obtain ⟨_,lt,hi,_,count⟩ := active st
  simp only [loaded,single,nil,and_true] at rest
  obtain ⟨eq,range⟩ := rest
  simp only [Term.eq,Term.holdsEq] at eq
  simp [Term.range,Term.and,Term.le,lowZero,eq] at range
  simp [plus,Term.range,Term.and,Term.le,numeric,lowZero,eq]
  omega

private theorem conversion (p : Schema.Program) (ρ : Valuation) (x : Layout) :
    Entails p ρ (start x ++ replied x false,[(x.z 8).range .Usize]) := by
  intro h
  obtain ⟨st,reply⟩ := append.mp (show Facts p ρ (start x ++ replied x false) from h)
  obtain ⟨lo,_,hi,_⟩ := active st
  obtain ⟨_,le,pos⟩ := status st reply
  simp only [Bool.false_eq_true,false_iff] at pos
  simp [Term.range,Term.and,Term.le,lowZero]
  omega

private theorem increased (h : Facts p ρ (increment x)) :
    0 < ((x.z 8).val p ρ).num ∧
    ((x.u 3).val p ρ).num + ((x.z 8).val p ρ).num ≤ (x.target.val p ρ).num ∧
    (x.u 14).val p ρ = (x.z 8).val p ρ := by
  simp only [increment,append,single,nil,and_true] at h
  obtain ⟨⟨st,reply⟩,cast⟩ := h
  obtain ⟨_,le,pos⟩ := status st reply
  simp only [Bool.false_eq_true,false_iff] at pos
  exact ⟨by omega,by omega,Term.holdsEq.mp cast⟩

private theorem addition (p : Schema.Program) (ρ : Valuation) (x : Layout) :
    Entails p ρ (increment x,[(plus (x.u 3) (x.u 14)).range .Usize]) := by
  intro h
  have inc : Facts p ρ (increment x) := h
  obtain ⟨pos,le,cast⟩ := increased inc
  simp only [increment,append] at inc
  obtain ⟨lo,_,hi,_⟩ := active inc.1.1
  simp [plus,Term.range,Term.and,Term.le,numeric,lowZero,cast]
  omega

private theorem progress (known : Known p ρ x) :
    Entails p ρ (advanced x,invariants x (x.u 16) (x.r 17) ++ [termination x]) := by
  intro h
  have all : Facts p ρ (advanced x) := h
  simp only [advanced,append,single,nil,and_true] at all
  obtain ⟨⟨inc,update⟩,add,copy,write⟩ := all
  obtain ⟨gt,le,cast⟩ := increased inc
  simp only [increment,append] at inc
  obtain ⟨n,c,pos,nonneg,lt,record⟩ := report known inc.1.1 update
  simp only [pos,Image.numInt] at le
  simp [Term.eq,plus,numeric,pos,cast] at add
  simp [Term.eq,add] at copy
  simp [Term.eq,Layout.put,copy,record] at write
  simp [invariants,termination,positive,Term.and,Term.le,Term.lt,Term.eq,Term.imp,minus,
    numeric,Layout.field,write,copy,pos]
  omega

private theorem failed (known : Known p ρ x) :
    Entails p ρ (start x ++ written x ++ replied x true,ensures x (x.u 3) (x.r 12)) := by
  intro h
  have all : Facts p ρ (start x ++ written x ++ replied x true) := h
  simp only [append] at all
  obtain ⟨⟨st,update⟩,reply⟩ := all
  obtain ⟨n,c,pos,nonneg,lt,record⟩ := report known st update
  obtain ⟨lo,testing,_,_⟩ := active st
  obtain ⟨lower,_,upper⟩ := status st reply
  have no := upper.mp rfl
  have nz : x.target.val p ρ ≠ Image.int 0 := by
    intro eq
    rw [eq,Image.numInt] at testing
    omega
  have smaller : (x.u 3).val p ρ ≠ x.target.val p ρ := by
    intro eq
    rw [eq] at testing
    omega
  rw [pos] at smaller
  simp only [pos,Image.numInt] at testing
  simp [ensures,positive,plus,Term.and,Term.le,Term.lt,Term.eq,Term.imp,
    numeric,Layout.field,record,pos,nz,smaller]
  omega

private theorem completed (known : Known p ρ x) :
    Entails p ρ (exitFacts x,ensures x (x.u 3) (x.r 2)) := by
  intro h
  have all : Facts p ρ (exitFacts x) := h
  simp only [exitFacts,guard,append,single,nil,and_true,Bool.false_eq_true,if_false] at all
  obtain ⟨⟨⟨posRange,shape⟩,inv⟩,set,no⟩ := all
  have ge := falsity set no
  obtain ⟨n,c,a,s,pos,record⟩ := known
  simp [invariants,Facts,positive,Term.imp,Term.lt,Term.and,Term.le,Term.eq,
    Layout.field,record,pos] at ge inv
  have lo : 0 ≤ c := by
    simp [reportShape,Term.range,Term.and,Term.le,Layout.field,record,lowZero] at shape
    exact shape.1.1
  have zero : x.target.val p ρ = Image.int 0 → (c = 0 ∧ s = Image.int 0) := by
    intro same
    simp [same] at ge inv
    have n0 : n = 0 := by omega
    exact ⟨by omega,inv.2.2.1 n0⟩
  simp [ensures,positive,Term.imp,Term.lt,Term.and,Term.le,Term.eq,Layout.field,record,pos]
  exact ⟨inv.1,zero,by omega,by omega,by omega⟩

theorem established (context : Known p ρ x) {group : Group} (inside : group ∈ groups x) :
    Entails p ρ group := by
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact progress context
  · exact difference _ _ _
  · exact attempts _ _ _
  · exact failed context
  · exact conversion _ _ _
  · exact addition _ _ _
  · exact completed context

private theorem applyGroup {group : Group} (ok : applies g group = true)
    (proof : Entails p ρ group) (hyps : ∀ t ∈ g.hyps, t.holds p ρ) : g.claim.holds p ρ := by
  simp only [applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact proof (fun t mem => hyps _ (ok.2 t mem)) g.claim ok.1

theorem valid (ok : accepts p x g = true) : g.Valid p := by
  intro ρ fit hyps
  simp only [accepts,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at ok
  rcases ok with start | ⟨⟨types,vars⟩,group,mem,test⟩
  · exact applyGroup start (init p ρ x) hyps
  · exact applyGroup test (established (known types vars fit) mem) hyps

#print axioms known
#print axioms established
#print axioms valid

end Makoto.S1.HostLive.StaticFlow.SendRows
