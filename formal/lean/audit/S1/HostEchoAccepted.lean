import HostEchoMain
import EchoAtomicBalance

/-! Ordinary steps along Echo's accepted socket path. These are separate
    from the completion cell. A failed spawn also counts as an attempt. -/
namespace Makoto.S1.EchoCounter.Accepted
open Schema Raw.Full HostLive.StaticFlow.EchoMainRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def seed (f : Func) (s : Store) : X Store := do
  let stmt ← must (f.body.bind (·[20]?))
  return (← perform f s stmt.kind).data

def tick (f : Func) (s : Store) : X Store := do
  let loop ← must (f.body.bind (·[21]?))
  let .While _ _ _ _ body _ := loop.kind | .error .invalid
  let test :: select :: save :: _ := body.drop 7 | .error .invalid
  let .If _ yes no := select.kind | .error .invalid
  let t ← perform f s test.kind
  let d ← perform f t.data select.kind
  let [assignNext] := if d.advice.condition then yes else no | .error .invalid
  let u ← perform f d.data assignNext.kind
  return (← perform f u.data save.kind).data

def accepts (f : Func) : Bool :=
  counterPath f && f.params.isEmpty && (f.locals[22]?).any (·.isMutable) &&
    match (f.body.bind (·[20]?) : Option Stmt) with
    | some ⟨.Let 22 (.Use (.Const (.Int "0" .U64))),31,_⟩ => true
    | _ => false

def testKind : StmtKind :=
  .Let 29 (.Binary .Lt (.Copy 22) (.Const (.Int "18446744073709551615" .U64)))

def incrementKind : StmtKind := .Let 30 (.Binary .Add (.Copy 22) (.Const (.Int "1" .U64)))

def retainKind : StmtKind := .Let 30 (.Use (.Copy 22))

def saveKind : StmtKind := .Assign ⟨22,[]⟩ (.Copy 30)

def path (f : Func) (s : Store) : X Store := do
  let t ← perform f s testKind
  let d ← branch t.data (.Copy 29)
  let u ← perform f d.data (if d.advice.condition then incrementKind else retainKind)
  return (← perform f u.data saveKind).data

variable {s : Store} {f : Func} {x : Int}

theorem shape (ok : counterPath f = true) : tick f s = path f s := by
  simp only [counterPath,Option.any_eq_true] at ok
  obtain ⟨loop,read,shape⟩ := ok
  split at shape <;> try contradiction
  split at shape <;> try contradiction
  rename_i eq
  simp only [tick,read,must,bind,Except.bind,eq,path,testKind,incrementKind,retainKind,saveKind]
  split <;> try rfl
  have guardStep (u : Store) (a b : Raw.Block) :
      perform f u (.If (.Copy 29) a b) = branch u (.Copy 29) := rfl
  rw [guardStep]
  split <;> try rfl
  rename_i d _
  cases d.advice.condition <;> rfl

theorem bound {i : Nat} {rv : Schema.Rvalue} {v : V}
    (done : compute s rv = .ok (v,s))
    (save : Raw.Full.assign s ⟨i,[]⟩ v = some (put s i v)) :
    perform f s (.Let i rv) = .ok {data := put s i v} := by
  rw [perform,done]
  change (do return {data := ← must (Raw.Full.assign s ⟨i,[]⟩ v)} : X Change) = _
  rw [save]
  rfl

theorem literal {k : String} {y : Int} (read : k.toInt? = some y)
    (fit : Raw.Data.inRange .U64 y = true) :
    readOperand s (.Const (.Int k .U64)) = some (word y,s) := by
  simp [readOperand,constant,read,fit,guard,word]

theorem started (ok : accepts f = true) (free : writable s 22) :
    seed f s = .ok (put s 22 (word 0)) ∧
    (put s 22 (word 0)).locals[22]? = some (word 0) := by
  have eq := (Bool.and_eq_true_iff.mp ok).2
  split at eq <;> try contradiction
  rename_i found
  obtain ⟨ins,value,_⟩ := installed free (wordLive 0)
  refine ⟨?_,value⟩
  simp only [seed,found,must,bind,Except.bind]
  have lit : readOperand s (.Const (.Int "0" .U64)) = some (word 0,s) :=
    literal (Int.toInt?_repr 0) (by decide)
  rw [bound (v := word 0) (by rw [compute,lit]; rfl) ins]
  rfl

def top : Int := 18446744073709551615

theorem tested (old : s.locals[22]? = some (word x)) (free : writable s 29) :
    let b := decide (x < top)
    let t := put s 29 (bit b)
    perform f s testKind = .ok {data := t} ∧
    branch t (.Copy 29) = .ok {data := t,advice := {condition := b}} := by
  let b := decide (x < top)
  obtain ⟨ins,found,_⟩ := installed free (bitLive b)
  have cmp : Raw.Full.binary .Lt (word x) (word top) = .ok (bit b) := rfl
  have lit : readOperand s (.Const (.Int "18446744073709551615" .U64)) = some (word top,s) :=
    literal (Int.toInt?_repr 18446744073709551615) (by decide)
  constructor
  · apply bound _ ins
    simp only [compute,must,copied old (wordLive _) (wordFree _),lit,bind,Except.bind,cmp]
    rfl
  · rw [branch,copied found (bitLive b) (bitFree b)]
    rfl

theorem added (old : s.locals[22]? = some (word x)) (room : x < top)
    (fit : Raw.Data.inRange .U64 x = true) :
    compute s (.Binary .Add (.Copy 22) (.Const (.Int "1" .U64))) = .ok (word (x+1),s) := by
  have lim : Raw.Data.inRange .U64 (x+1) = true :=
    @HostLive.StaticFlow.EchoMainRows.safe ⟨fun _ _ => .int 0,fun _ _ => False⟩ x fit room
  have checked : Raw.Full.exact false 64 (x+1) = .ok (x+1) := if_pos ((rangeEq _ _).mp lim)
  have add : Raw.Full.binary .Add (word x) (word 1) = .ok (word (x+1)) := by
    change (do return number (← Raw.Full.exact false 64 (x+1)) .U64 : X V) = _
    rw [checked]
    rfl
  have lit : readOperand s (.Const (.Int "1" .U64)) = some (word 1,s) :=
    literal (Int.toInt?_repr 1) (by decide)
  simp only [compute,must,copied old (wordLive _) (wordFree _),lit,bind,Except.bind,add]
  rfl

theorem selected (old : s.locals[22]? = some (word x)) (free : writable s 30)
    (fit : Raw.Data.inRange .U64 x = true) :
    perform f s (if decide (x < top) then incrementKind else retainKind) =
      .ok {data := put s 30 (word (min (x+1) top))} := by
  simp only [decide_eq_true_eq]
  split
  · rename_i lt
    rw [show min (x+1) top = x+1 by omega]
    exact bound (added old lt fit) (installed free (wordLive _)).1
  · have hi : x < (2:Int)^64 := ((rangeEq _ _).mp fit).2
    have eq : min (x+1) top = x := by unfold top at *; omega
    rw [eq]
    apply bound _ (installed free (wordLive _)).1
    rw [compute,copied old (wordLive _) (wordFree _)]
    rfl

theorem saved {y : Int} (ok : accepts f = true) (old : s.locals[22]? = some (word x))
    (next : s.locals[30]? = some (word y)) :
    perform f s saveKind = .ok {data := put s 22 (word y)} := by
  simp only [accepts,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨_,params⟩,d,decl,mutableFlag⟩,_⟩ := ok
  have write := (installed (s := s) (i := 22) ⟨_,old,wordFree _⟩ (wordLive y)).1
  simp only [saveKind,perform,decl,params,mutableFlag,must,require,copied next (wordLive _) (wordFree _),
    write,bind,Except.bind]
  rfl

def result (s : Store) (x : Int) : Store :=
  let afterTest := put s 29 (bit (decide (x < top)))
  let y := word (min (x+1) top)
  put (put afterTest 30 y) 22 y

theorem advance (ok : accepts f = true) (old : s.locals[22]? = some (word x))
    (testOk : writable s 29) (dstOk : writable s 30) (fit : Raw.Data.inRange .U64 x = true) :
    tick f s = .ok (result s x) ∧
      (result s x).locals[22]? = some (word (min (x+1) top)) ∧
      (∀ i, i ≠ 22 → i ≠ 29 → i ≠ 30 → (result s x).locals[i]? = s.locals[i]?) := by
  let b := decide (x < top)
  let t := put s 29 (bit b)
  let y := min (x+1) top
  let u := put t 30 (word y)
  obtain ⟨_,_,same⟩ := installed testOk (bitLive b)
  have old' : t.locals[22]? = some (word x) := (same 22 (by decide)).trans old
  have dstOk' : writable t 30 := by
    unfold writable
    rw [show t.locals[30]? = _ from same 30 (by decide)]
    exact dstOk
  obtain ⟨_,next,rest⟩ := installed dstOk' (wordLive y)
  have old'' : u.locals[22]? = some (word x) := (rest 22 (by decide)).trans old'
  obtain ⟨_,out,untouched⟩ := installed (s := u) (i := 22) ⟨_,old'',wordFree _⟩ (wordLive y)
  refine ⟨?_,out,fun i r r' r'' => (untouched i r).trans ((rest i r'').trans (same i r'))⟩
  have pathOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  obtain ⟨test,seen⟩ := tested (f := f) old testOk
  rw [shape pathOk]
  simp only [path,test,bind,Except.bind,seen]
  have choose := selected (f := f) old' dstOk' fit
  simp only [t,b] at choose
  simp only [choose]
  rw [saved ok old'' next]
  rfl

#print axioms started
#print axioms advance
end Makoto.S1.EchoCounter.Accepted
