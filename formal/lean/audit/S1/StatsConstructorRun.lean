import StatsConstructorChecked
import DataCallRun

/-! The three statements run on the ordinary S1 machine. A literal only
    has to fit its field to execute. The additional semantic condition
    comes entirely from the generated questions. -/
namespace Makoto.S1.Raw.Full.StatsConstructor
open Schema Goal StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Program} {f : Func} {c : Plan} {fid : Nat}

def budget : Budget := ⟨3,1⟩
def firstStore : Store := ⟨[empty,empty],[],[]⟩
def middle (c : Plan) : Store := ⟨[c.result,empty],[],[]⟩
def finalStore (c : Plan) : Store := ⟨[empty,c.result],[],[]⟩

private theorem form {a b : String} (f : Func)
    (one : constant (.Int a c.layout.word) = some (number c.first c.layout.word))
    (two : constant (.Int b c.layout.word) = some (number c.second c.layout.word)) :
    perform f firstStore (.Let 0 (.Struct c.layout.base [.Const (.Int a c.layout.word),
      .Const (.Int b c.layout.word)])) = .ok {data := middle c} := by
  have read : readAll firstStore [.Const (.Int a c.layout.word),.Const (.Int b c.layout.word)] =
      some ([number c.first c.layout.word,number c.second c.layout.word],firstStore) := by
    simp [readAll,readOperand,one,two]
  simp only [perform,compute,read,bindOk,mustOk,pureOk,Prod.exists,Option.some.injEq,Prod.mk.injEq]
  refine ⟨_,_,⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩,_,?_,rfl⟩
  simp [assign,locate,get,resolve,patch,guard,firstStore,middle,Store.replace,Plan.result,
    StatsRefinement.value,empty,number,Value.owners,Kind.owns,Value.live,Value.every,filled]

private theorem convert (c : Plan) (f : Func) :
    perform f (middle c) (.Let 1 (.Coerce (.Move 0))) = .ok {data := finalStore c} := by
  simp only [perform,compute,bindOk,mustOk,pureOk,Prod.exists]
  refine ⟨c.result,firstStore,?_,_,?_,rfl⟩
  all_goals simp [readOperand,load,assign,locate,get,resolve,patch,guard,firstStore,middle,finalStore,Store.replace,Plan.result,
    StatsRefinement.value,empty,number,Value.owners,Kind.owns,Value.live,Value.every,filled]

private theorem returned (c : Plan) (f : Func) :
    perform f (finalStore c) (.Return (some (.Move 1))) =
      .ok {data := firstStore,result := some c.result} := by
  simp only [perform,bindOk,mustOk,pureOk,Prod.exists]
  refine ⟨c.result,firstStore,?_,rfl⟩
  simp [readOperand,load,locate,get,resolve,guard,firstStore,finalStore,Store.replace,Plan.result,
    StatsRefinement.value,number,Value.live,Value.every,filled]

private theorem prepared (ok : Checked p f c) :
    init p f [] = some firstStore ∧
    typed p f (middle c) = true ∧ typed p f (finalStore c) = true ∧
    typed p f firstStore = true ∧ finish p f firstStore c.result = true := by
  have slots := ok.slots
  unfold locals at slots
  split at slots <;> try contradiction
  rename_i _ _ _ _ _ _ eq
  simp only [decide_eq_true_eq] at slots
  obtain ⟨rfl,eqi,_⟩ := slots
  rw [← eqi] at eq
  obtain ⟨_,⟨_,_,_,dd,fs⟩,⟨_,rr,rb,_⟩⟩ := declared ok.recognized
  simp [init,ok.params,ok.ret,eq,slotKinds,guard,firstStore,middle,finalStore,typed,Plan.result,
    StatsRefinement.value,fits,empty,number,rr,rb,dd,fs,ok.left,ok.right,
    finish,Store.inventory,Store.ids,Value.owners,Kind.owns,Value.live,Value.every,filled]

private def At (p : Program) (f : Func) (n : Nat) (z : Config Window) (s : Store) (v : Value) :=
  ∃ out, drive machine Full.engine p f budget n z s = .success out ∧ out.value = v

private theorem proceed {z w : Config Window} {n : Nat} {s t : Store} {v : Value}
    (enough : spent machine budget z = false)
    (act : effectAt machine Full.engine p f s z.live.stack = .ok {data := t})
    (typed' : typed p f t = true)
    (next : step machine p budget {} z = ⟨.next,.running,w⟩)
    (later : At p f n w t v) : At p f (n+1) z s v := by
  obtain ⟨out,run,result⟩ := later
  refine ⟨{out with choices := {}::out.choices, history := t::out.history},?_,result⟩
  have shape : Full.engine.shape p f t = true := typed'
  rw [drive]
  simp only [enough,Bool.false_eq_true,↓reduceIte,act,shape,next,run,Outcome.before]

private theorem stop {z w : Config Window} {s t : Store} {v : Value}
    (enough : spent machine budget z = false)
    (act : effectAt machine Full.engine p f s z.live.stack = .ok {data := t,result := some v})
    (typed' : typed p f t = true)
    (next : step machine p budget {} z = ⟨.ret,.returned,w⟩)
    (done : finish p f t v = true) : At p f 1 z s v := by
  refine ⟨⟨w,t,v,[{}],[t]⟩,?_,rfl⟩
  have shape : Full.engine.shape p f t = true := typed'
  have end' : Full.engine.finish p f t v = true := done
  rw [drive]
  simp only [enough,Bool.false_eq_true,↓reduceIte,act,shape,next,end']

def cursor (fid : Nat) (code : Block) (n : Nat) : Config Window :=
  ⟨⟨fid,[.block ⟨code,n⟩],false,false⟩,[],n⟩

theorem runs (index : p.fns[fid]? = some f) (ok : Checked p f c) :
    ∃ out, Calls.enter p fid [] budget 3 = .success out ∧ out.value = c.result := by
  obtain ⟨ready,typed1,typed2,typed3,done⟩ := prepared ok
  obtain ⟨a,b,k,sa,sb,sc,one,two,body⟩ := ok.body
  let code : Block :=
    [⟨.Let 0 (.Struct c.layout.base [.Const (.Int a c.layout.word),.Const (.Int b c.layout.word)]),k,sa⟩,
      ⟨.Let 1 (.Coerce (.Move 0)),c.introSite,sb⟩,⟨.Return (some (.Move 1)),c.returnSite,sc⟩]
  have returned' : At p f 1 (cursor fid code 2) (finalStore c) c.result :=
    stop (w := cursor fid code 3) rfl (returned c f) typed3 rfl done
  have convert' : At p f 2 (cursor fid code 1) (middle c) c.result :=
    proceed rfl (convert c f) typed2 rfl returned'
  have start : At p f 3 (cursor fid code 0) firstStore c.result :=
    proceed rfl (form f one two) typed1 rfl convert'
  obtain ⟨out,run,result⟩ := start
  have run' := (Calls.agrees (g := f) index).1 _ run
  have atStart : beginAt machine p fid = some (cursor fid code 0) := by
    simp only [beginAt,index,Option.bind_eq_bind,Option.bind_some,body]
    rfl
  have plain : ∀ q ∈ f.params, q.mode = .Value := by simp [ok.params]
  refine ⟨Calls.raised fid budget out,?_,result⟩
  unfold Calls.enter
  simp only [index,atStart,Calls.prepareSame plain,ready,Calls.bootLone plain]
  exact run'

/-- The machine runs even for false postconditions. For this constructor
    family all generated obligations are valid exactly when the returned
    value satisfies its declaration and both decoded contract clauses. -/
theorem sound [Meaning] {qs : List Question} (index : p.fns[fid]? = some f)
    (made : goals p f = some qs) :
    ∃ out, Calls.enter p fid [] budget 3 = .success out ∧ Calls.Ensures p fid [] budget 3 out ∧
      (AllValid p qs ↔
        (∃ i, f.ret = .Refined i ∧ Valid p i out.value) ∧
        ∀ clause ∈ f.ensures, satisfied out.value clause = some true) := by
  obtain ⟨c,read,rfl⟩ := Option.map_eq_some_iff.mp made
  have ok := checked read
  obtain ⟨out,ran,result⟩ := runs index ok
  refine ⟨out,ran,Calls.ensured ran,?_⟩
  simp [result,ok.ret,checked_iff read]

end Makoto.S1.Raw.Full.StatsConstructor
