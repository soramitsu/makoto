import FrameFlatMachine

/-! The linear machine takes the passes of the cursor driver, except that
    it runs on where a cursor of a finished block would be removed. Both
    stop at the same statement. The end of a then-block and of a loop body
    are passes of both, because the code has a jump there. -/

namespace NativeProof.Frames.Flat
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

abbrev Plain := World Unit Slots Value

def Same (p : Program) (a : Cursor.Activation) (u : Point Slots) : Prop :=
  a.slots = u.slots ∧ a.link = u.link ∧ ∃ f, p u.fn = some f ∧ Sits (code f) a.conts u.pc

inductive Stack (p : Program) : List Cursor.Activation → List (Point Slots) → Prop where
  | nil : Stack p [] []
  | cons {a : Cursor.Activation} {u : Point Slots} {as : List Cursor.Activation}
      {us : List (Point Slots)} (top : Same p a u) (rest : Stack p as us) :
      Stack p (a::as) (u::us)

/-- The first frame has `size` parameters and no caller. -/
def Root (size : Nat) : Cursor.Link → List (Point Slots) → Prop
  | l,[] => l = ⟨size,none⟩
  | _,u::us => Root size u.link us

/-- The driver cuts the slots of the first frame to its parameters. The
    machine leaves them as they are. -/
inductive Rel (p : Program) (size : Nat) : Cursor.Machine → Plain → Prop where
  | live {n : Nat} {a : Cursor.Activation} {u : Point Slots} {rest : List Cursor.Activation}
      {points : List (Point Slots)} (top : Same p a u) (same : Stack p rest points)
      (root : Root size u.link points) :
      Rel p size (.active n (a::rest)) ⟨(),.active n (u::points)⟩
  | done {n : Nat} {v : Value} {s : Slots} :
      Rel p size (.returned n v (Cursor.truncate s size)) ⟨(),.returned n v s⟩

def Goes (p : Program) (size : Nat) (r : Option Plain) : Option Cursor.Machine → Prop
  | none => r = none
  | some y => ∃ w, r = some w ∧ Rel p size y w

def Follows (p : Program) (size : Nat) (u : Plain) : Option Cursor.Machine → Prop
  | none => step values p u = none
  | some y => Rel p size y u ∨ ∃ w, step values p u = some w ∧ Rel p size y w

variable {p : Program} {fs : Signatures} {f g : TypedFn} {s : Slots} {k : List Cursor.Cursor}
    {l : Cursor.Link} {rest : List Cursor.Activation} {points : List (Point Slots)}
    {m id pc size : Nat} {a : TStmt} {x : Cursor.Machine} {u : Plain}

theorem Goes.follows {r : Option Cursor.Machine} (go : Goes p size (step values p u) r) :
    Follows p size u r := by
  cases r with
  | none => exact go
  | some y => exact .inr go

theorem Stack.length (same : Stack p rest points) : rest.length = points.length := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem live {n : Nat} {t : Slots} (target : p id = some f) (sits : Sits (code f) k pc)
    (same : Stack p rest points) (root : Root size l points) :
    Rel p size (.active n (⟨t,k,l⟩ :: rest)) ⟨(),.active n (⟨id,pc,t,l⟩ :: points)⟩ :=
  .live ⟨rfl,rfl,f,target,sits⟩ same root

private theorem plainly (target : p id = some f) (after : Sits (code f) k (pc+1))
    (same : Stack p rest points) (root : Root size l points)
    (cursor : Cursor.statement p m s k l rest a =
      (plain s a).map fun t => .active m (⟨t,k,l⟩ :: rest))
    (flat : statement values p (code f) () m id (pc+1) s l points a =
      (plain s a).map fun t => ⟨(),.active m (⟨id,pc+1,t,l⟩ :: points)⟩) :
    Goes p size (statement values p (code f) () m id (pc+1) s l points a)
      (Cursor.statement p m s k l rest a) := by
  rw [cursor,flat]
  cases plain s a with
  | none => rfl
  | some t => exact ⟨_,rfl,live target after same root⟩

private theorem returns {v : Value} (chain : Raw.Chain fs g l rest)
    (same : Stack p rest points) (root : Root size l points) :
    Goes p size (resume values () m s l points v) (Cursor.finish m s l rest v) := by
  cases chain with
  | root =>
    cases same
    cases (show Cursor.Link.mk _ _ = _ from root)
    exact ⟨_,rfl,.done⟩
  | @parent _ g' t k' l' rest' d args _ _ _ _ _ _ =>
    cases same with
    | @cons _ u _ us top below =>
      obtain ⟨slots,link,f',target,sits⟩ := top
      rcases u with ⟨id',pc',t',link'⟩
      simp only at slots link target sits
      subst slots link
      have roots : Cursor.writeRoots (Cursor.truncate s args.length) t (Cursor.entries 0 args) =
          Cursor.writeRoots s t (Cursor.entries 0 args) :=
        (Cursor.prefixRestore s t args).trans (Cursor.sparse s t 0 args).symm
      simp only [Cursor.finish,resume,values,settle,roots,Option.bind_eq_bind]
      cases Cursor.writeRoots s t (Cursor.entries 0 args) with
      | none => rfl
      | some post =>
        simp only [Option.bind_some]
        cases put post d v with
        | none => rfl
        | some next => exact ⟨_,rfl,live target sits below root⟩

theorem dispatch (typed : Typed g.locals s)
    (decl : checkStmt g.locals g.signature fs a = true) (chain : Raw.Chain fs g l rest)
    (target : p id = some f) (here : At (code f) pc (layout pc a))
    (after : Sits (code f) k (pc + width a)) (same : Stack p rest points)
    (root : Root size l points) :
    Goes p size (statement values p (code f) () m id (pc+1) s l points a)
      (Cursor.statement p m s k l rest a) := by
  cases a with
  | letv d e =>
    rw [width] at after
    apply plainly target after same root
    · simp only [checkStmt,Bool.and_eq_true] at decl
      obtain ⟨_,_,inf⟩ := Raw.same decl.2
      have eq := Raw.projection typed inf
      simp only [Cursor.statement,plain,← eq]
      cases RuntimeEval.eval s e with
      | none => rfl
      | some v => cases h : put s d v.val <;> simp [h]
    · simp only [statement,values,plain]
      cases Raw.value s e with
      | none => rfl
      | some v => cases h : put s d v <;> simp [h]
  | assign pl o =>
    rw [width] at after
    apply plainly target after same root
    · simp only [Cursor.statement,plain]
      cases o.typed (read s) with
      | none => rfl
      | some v => cases h : writeAt s pl v <;> simp [h]
    · simp only [statement,values,plain]
      cases o.typed (read s) with
      | none => rfl
      | some v => cases h : writeAt s pl v <;> simp [h]
  | bounds d o pl =>
    rw [width] at after
    apply plainly target after same root
    · simp only [Cursor.statement,plain]
      cases Cursor.index s o with
      | none => rfl
      | some i =>
        cases Cursor.length s pl with
        | none => rfl
        | some n => cases h : storeBounds s d i n <;> simp [h]
    · simp only [statement,values,plain]
      cases Cursor.index s o with
      | none => rfl
      | some i =>
        cases Cursor.length s pl with
        | none => rfl
        | some n => cases h : storeBounds s d i n <;> simp [h]
  | branch o yes no =>
    obtain ⟨other,yesAt,over,noAt⟩ := fork here
    rw [width] at after
    simp only [Cursor.statement,statement,values,other,Option.bind_eq_bind,Option.bind_some]
    cases Cursor.flag s o with
    | none => rfl
    | some b =>
      refine ⟨_,rfl,?_⟩
      cases b with
      | true =>
        refine live target (.hop (Nat.zero_le _) (by simpa using yesAt) (by simpa using over) ?_) same root
        exact (by omega : pc+(3+widths yes+widths no) = pc+3+widths yes+widths no) ▸ after
      | false =>
        refine live target (.fall (Nat.zero_le _) (by simpa using noAt) ?_) same root
        rw [List.drop_zero]
        exact (by omega : pc+(3+widths yes+widths no) = pc+3+widths yes+widths no) ▸ after
  | loop h o b =>
    rw [width] at after
    exact ⟨_,rfl,live target (.top (round here)
      ((by omega : pc+(6+widths h+widths b) = pc+6+widths h+widths b) ▸ after) rfl) same root⟩
  | ret o =>
    simp only [Cursor.statement,statement,values,Option.bind_eq_bind]
    cases o.typed (read s) with
    | none => rfl
    | some v => exact returns chain same root
  | call d callee args =>
    rw [width] at after
    simp only [Cursor.statement,statement,values,Option.bind_eq_bind]
    cases found : p callee with
    | none => rfl
    | some child =>
      by_cases arity : args.length = child.signature.params.length
      · cases built : Cursor.bind s 0 args with
        | none => simp [guard,arity,Goes]
        | some b =>
          by_cases fits : b.params.length ≤ child.locals.length
          · have depth := same.length
            by_cases room : points.length + 1 < maxDepth
            · simp only [guard,arity,fits,depth,room,if_true,Option.bind_some,Option.map_some,
                Option.pure_def]
              exact ⟨_,rfl,.live ⟨rfl,rfl,child,found,entry child⟩
                (.cons ⟨rfl,rfl,f,target,after⟩ same) root⟩
            · simp [guard,arity,fits,depth,room,Goes]
              trivial
          · simp [guard,arity,fits,Goes]
            trivial
      · simp [guard,arity,Goes]
        trivial

theorem follow (safe : Raw.Safe fs x) (rel : Rel p size x u) :
    Follows p size u (Cursor.next p x) := by
  cases rel with
  | done => rfl
  | @live n act pt rest below top same root =>
    rcases act with ⟨s,k,l⟩
    rcases pt with ⟨id,pc,t,l'⟩
    obtain ⟨slots,link,f,target,sits⟩ := top
    simp only at slots link target sits
    subst slots link
    obtain ⟨g,_,typed,ready,chain⟩ := safe
    cases k with
    | nil =>
      cases sits with
      | done last => simp [Cursor.next,Follows,step,target,last,pass]
    | cons c k =>
      cases c with
      | block stmts i =>
        by_cases atEnd : i = stmts.length
        · subst i
          have silent : Cursor.next p (.active n (⟨s,.block stmts stmts.length :: k,l⟩ :: rest)) =
              some (.active n (⟨s,k,l⟩ :: rest)) := by simp [Cursor.next]
          rw [silent]
          cases sits with
          | fall _ _ next =>
            rw [List.drop_length,widths] at next
            exact .inl (live target next same root)
          | hop _ _ over next =>
            rw [List.drop_length,widths,Nat.add_zero] at over
            exact .inr ⟨_,by simp [step,target,over,pass],live target next same root⟩
        cases got : stmts[i]? with
        | none =>
          have fit : i ≤ stmts.length := by cases sits <;> assumption
          have := List.getElem?_eq_none_iff.mp got
          omega
        | some a =>
          obtain ⟨here,after⟩ := sits.next got
          obtain ⟨_,first⟩ := starts pc a
          have word := (first ▸ here).first
          obtain ⟨decl,_⟩ := Raw.nextStmt ready got
          cases paid : RuntimeEntry.step n maxSteps with
          | none => simp [Cursor.next,atEnd,got,paid,Follows,step,target,word,pass]
          | some m =>
            have go := dispatch (m := m) typed decl chain target here after same root
            have left : Cursor.next p (.active n (⟨s,.block stmts i :: k,l⟩ :: rest)) =
                Cursor.statement p m s (.block stmts (i+1) :: k) l rest a := by
              simp [Cursor.next,atEnd,got,paid]
            have right : step values p ⟨(),.active n (⟨id,pc,s,l⟩ :: below)⟩ =
                statement values p (code f) () m id (pc+1) s l below a := by
              simp [step,target,word,pass,paid]
            rw [left]
            exact Goes.follows (right ▸ go)
      | loop h o b phase =>
        cases sits with
        | @top i _ _ _ _ _ loop next pos =>
          subst pos
          have word := loop.top
          cases paid : RuntimeEntry.step n maxSteps with
          | none => simp [Cursor.next,paid,Follows,step,target,word,pass]
          | some m =>
            have left : Cursor.next p (.active n (⟨s,.loop h o b .top :: k,l⟩ :: rest)) =
                some (.active m (⟨s,.block h 0 :: .loop h o b .head :: k,l⟩ :: rest)) := by
              simp [Cursor.next,paid]
            rw [left]
            refine .inr ⟨⟨(),.active m (⟨id,i+1+2,s,l⟩ :: below)⟩,
              by simp [step,target,word,pass,paid],?_⟩
            refine live target (.fall (Nat.zero_le _) (by simpa using loop.head) ?_) same root
            rw [List.drop_zero]
            exact .head loop next rfl
        | @head i _ _ _ _ _ loop next pos =>
          subst pos
          have word := loop.test
          have out := loop.leave
          cases test : Cursor.flag s o with
          | none => simp [Cursor.next,test,Follows,step,target,word,pass,values]
          | some v =>
            cases v with
            | false =>
              have left : Cursor.next p (.active n (⟨s,.loop h o b .head :: k,l⟩ :: rest)) =
                  some (.active n (⟨s,k,l⟩ :: rest)) := by simp [Cursor.next,test]
              rw [left]
              exact .inr ⟨⟨(),.active n (⟨id,i+6+widths h+widths b,s,l⟩ :: below)⟩,
                by simp [step,target,word,pass,values,test,out],live target next same root⟩
            | true =>
              have left : Cursor.next p (.active n (⟨s,.loop h o b .head :: k,l⟩ :: rest)) =
                  some (.active n (⟨s,.block b 0 :: .loop h o b .body :: k,l⟩ :: rest)) := by
                simp [Cursor.next,test]
              rw [left]
              refine .inr ⟨⟨(),.active n (⟨id,i+3+widths h+2,s,l⟩ :: below)⟩,
                by simp [step,target,word,pass,values,test,out],?_⟩
              have move : i+3+widths h+2 = i+5+widths h := by omega
              rw [move]
              refine live target (.fall (Nat.zero_le _) (by simpa using loop.body) ?_) same root
              rw [List.drop_zero]
              exact .body loop next rfl
        | @body i _ _ _ _ _ loop next pos =>
          subst pos
          have word := loop.again
          have left : Cursor.next p (.active n (⟨s,.loop h o b .body :: k,l⟩ :: rest)) =
              some (.active n (⟨s,.loop h o b .top :: k,l⟩ :: rest)) := rfl
          rw [left]
          exact .inr ⟨⟨(),.active n (⟨id,i+1,s,l⟩ :: below)⟩,
            by simp [step,target,word,pass],live target (.top loop next rfl) same root⟩

/-- The end of a run beside the answer of the driver. -/
def Ends (size : Nat) (r : Option Plain) : Option (Nat × Value × Slots) → Prop
  | none => r = none
  | some (n,v,finals) =>
    ∃ s, finals = Cursor.truncate s size ∧ r = some ⟨(),.returned n v s⟩

theorem runs {fuel : Nat} {st : Frames.State} (checked : Raw.Checked p fs)
    (safe : Raw.Safe fs x) (rel : Rel p size x u) (before : Cursor.Matches x st)
    (enough : Cursor.clock st ≤ fuel) :
    ∃ few ≤ fuel, ∀ more ≥ few, Ends size (run values p more u) (Cursor.execute p fuel x) := by
  induction fuel generalizing x u st with
  | zero =>
    cases rel with
    | done => exact ⟨0,Nat.le_refl _,fun more _ => ⟨_,rfl,by cases more <;> rfl⟩⟩
    | @live n act pt rest below top same root =>
      have go := follow safe (.live top same root)
      cases hit : Cursor.next p (.active n (act::rest)) with
      | none =>
        rw [hit] at go
        exact ⟨0,Nat.le_refl _,fun more _ => blocked go ⟨_,_,_,rfl⟩ more⟩
      | some y =>
        obtain ⟨_,_,strict⟩ := Cursor.advance before hit
        have := Cursor.charged strict
        omega
  | succ fuel ih =>
    cases rel with
    | done => exact ⟨0,Nat.zero_le _,fun more _ => ⟨_,rfl,by cases more <;> rfl⟩⟩
    | @live n act pt rest below top same root =>
      have go := follow safe (.live top same root)
      cases hit : Cursor.next p (.active n (act::rest)) with
      | none =>
        rw [hit] at go
        refine ⟨0,Nat.zero_le _,fun more _ => ?_⟩
        simp only [Cursor.execute,hit,Option.bind_eq_bind,Option.bind_none]
        exact blocked go ⟨_,_,_,rfl⟩ more
      | some y =>
        obtain ⟨_,after,strict⟩ := Cursor.advance before hit
        have paid := Cursor.charged strict
        have safely := Raw.preserved checked safe hit
        simp only [Cursor.execute,hit,Option.bind_eq_bind,Option.bind_some]
        rw [hit] at go
        rcases go with silent | ⟨w,moved,related⟩
        · obtain ⟨few,within,done⟩ := ih safely silent after (by omega)
          exact ⟨few,by omega,done⟩
        obtain ⟨few,within,done⟩ := ih safely related after (by omega)
        refine ⟨few+1,by omega,fun more larger => ?_⟩
        obtain ⟨more,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le few)) larger)
        have := done more (by omega)
        simpa [run,moved] using this

theorem started {args : List Value} (target : p id = some f) :
    Rel p args.length (Cursor.start f args) (enter id f args) :=
  .live ⟨rfl,rfl,f,target,entry f⟩ .nil rfl

/-- At the bound of the driver, and above it, the machine gives the answer
    of the driver or none. It never needs more passes than the driver. -/
theorem executed {args : List Value} (checked : Raw.Checked p fs) (target : p id = some f)
    (safe : Raw.Safe fs (Cursor.start f args)) :
    ∃ few ≤ Cursor.budget, ∀ more ≥ few,
      Ends args.length (run values p more (enter id f args)) (Cursor.execute p Cursor.budget (Cursor.start f args)) :=
  runs checked safe (started target) (.live .base) (Nat.le_refl _)

run_cmd do
  checkNativeProofAxioms ``dispatch
  checkNativeProofAxioms ``follow
  checkNativeProofAxioms ``runs
  checkNativeProofAxioms ``executed

end NativeProof.Frames.Flat
