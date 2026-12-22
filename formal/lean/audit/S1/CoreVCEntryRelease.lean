import CoreVCEntryTable

/-! The release hash is always computed on the original Core bytes.
Only private procedure VC generation uses the table projection. -/
namespace Makoto.S1.CoreVC.Native.Entry
open Bridge NativeProof EvidenceReplay Windows Verify Published CoreJson
set_option autoImplicit false
set_option maxHeartbeats 4000000

def namedMain (doc : J) : Bool :=
  match field doc "entry_points" with
  | some (.arr [.str name]) => name == "main::main"
  | _ => false

def inventory (p : Schema.Program) (i : Nat) (f : Schema.Func) (gs : List Goal) :=
  (Auto.mode (table p i f)).accepts (table p i f) 32 ⟨2,gs,gs.map Goal.lines⟩

def inspect (k : DirectAffineGoal.Kernel) (prelude : Bytes) (x : Package) : Option Bool := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let labels ← Identity.labels doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let i ← p.entry
  let f ← p.fns[i]?
  let code ← program f
  scan p f code []
  let ds := table p i f
  let gs ← (Auto.mode ds).goals ds 32
  let rs ← attach x.files h.rows
  let plans ← Auto.plans gs rs
  return decide (CoreBytes.encode 256 doc = some (packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (packBytes x.core) ∧
      Published.Aligned x.files h.rows gs ∧ Identity.Bound prelude x labels h gs) &&
    namedMain doc && shape p i f && inventory p i f gs && series k h.base gs rs plans

def check (k : DirectAffineGoal.Kernel) (prelude : Bytes) (x : Package) :=
  (inspect k prelude x).getD false

variable {k : DirectAffineGoal.Kernel} {prelude : Bytes} {x : Package}

theorem check_iff : check k prelude x = true ↔
    ∃ doc h labels tree p i f code gs rs plans,
      Verify.parse 256 x.ofuda = some doc ∧ Published.decode doc = some h ∧
      Identity.labels doc = some labels ∧ Verify.parse 256 x.core = some tree ∧
      Schema.decode tree = some p ∧ p.entry = some i ∧ p.fns[i]? = some f ∧
      program f = some code ∧ scan p f code [] = some () ∧
      (Auto.mode (table p i f)).goals (table p i f) 32 = some gs ∧
      attach x.files h.rows = some rs ∧ Auto.plans gs rs = some plans ∧
      CoreBytes.encode 256 doc = some (packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (packBytes x.core) ∧
      Published.Aligned x.files h.rows gs ∧ Identity.Bound prelude x labels h gs ∧
      namedMain doc = true ∧ shape p i f = true ∧ inventory p i f gs = true ∧
      series k h.base gs rs plans = true := by
  have test : check k prelude x = true ↔ inspect k prelude x = some true := by
    unfold check
    cases inspect k prelude x <;> simp
  rw [test]
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨d,a,h,b,l,c,t,e,p,j,i,r,f,s,code,u,_,v,gs,w,rs,y,plans,z,⟨⟨⟨⟨enc,raw,align,ids⟩,m⟩,sh⟩,inv⟩,ok⟩
    exact ⟨d,h,l,t,p,i,f,code,gs,rs,plans,a,b,c,e,j,r,s,u,v,w,y,z,enc,raw,align,ids,m,sh,inv,ok⟩
  · rintro ⟨d,h,l,t,p,i,f,code,gs,rs,plans,a,b,c,e,j,r,s,u,v,w,y,z,enc,raw,align,ids,m,sh,inv,ok⟩
    exact ⟨d,a,h,b,l,c,t,e,p,j,i,r,f,s,code,u,(),v,gs,w,rs,y,plans,z,⟨⟨⟨⟨enc,raw,align,ids⟩,m⟩,sh⟩,inv⟩,ok⟩

theorem sound (ok : check k prelude x = true) :
    ∃ doc h labels p gs rs, Verify.parse 256 x.ofuda = some doc ∧
      namedMain doc = true ∧ Identity.labels doc = some labels ∧
      CoreBytes.Projected (packBytes x.ofuda) Published.decode h ∧
      CoreBytes.Projected (packBytes x.core) Schema.decode p ∧
      Published.Aligned x.files h.rows gs ∧ Associated x.files h.rows rs ∧
      Identity.Bound prelude x labels h gs ∧ Valid gs ∧
      (rs.map Receipt.bytes).Nodup ∧
      (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf h.base gs rs) ∧ Correct p := by
  obtain ⟨doc,h,d,tree,p,i,f,code,gs,rs,plans,a,b,c,_,j,r,s,u,v,_,y,_,enc,raw,
          align,ids,m,sh,inv,done⟩ := check_iff.mp ok
  have cert := (complete_list done).2
  have valid := all_valid cert
  have fmt := (mode_iff.mp (show (Auto.mode (table p i f)).accepts (table p i f) 32
    ⟨2,gs,gs.map Goal.lines⟩ = true from inv)).2
  have order := Native.ledger fmt cert
  have good : Auto.Correct (table p i f) :=
    Auto.outcomes (Verify.execute (inv := ⟨2,gs,gs.map Goal.lines⟩) inv valid)
  exact ⟨doc,h,d,p,gs,rs,a,m,c,⟨256,doc,enc,b⟩,⟨256,tree,raw,j⟩,align,attached y,ids,
    valid,order.2.1,order.2.2,main r s sh u v good⟩

theorem total (ok : check k prelude x = true) :
    (∃ p, CoreBytes.Projected (packBytes x.core) Schema.decode p) ∧
    ∀ q, CoreBytes.Projected (packBytes x.core) Schema.decode q → Correct q := by
  obtain ⟨_,_,_,p,_,_,_,_,_,_,read,_,_,_,_,_,_,result⟩ := sound ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q h
  cases h.unique read
  exact result

#print axioms check_iff
#print axioms sound
#print axioms total
end Makoto.S1.CoreVC.Native.Entry
