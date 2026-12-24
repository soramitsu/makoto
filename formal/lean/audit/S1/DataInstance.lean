import DataInvariant

/-! A symbolic verification condition for dropping two argument boxes in
    a fixed order. The resource names and both payloads are arbitrary. -/
namespace Makoto.S1.Raw.Data.Example
open Schema Invariant
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

def dropStmt (n : Nat) : Stmt := ⟨.Drop ⟨n,[]⟩,n+1,⟨0,0,0⟩⟩
def retStmt : Stmt := ⟨.Return none,3,⟨0,0,0⟩⟩
def code := [dropStmt 0, dropStmt 1, retStmt]

def slot (name : String) : LocalDecl :=
  ⟨.Source name 0,.Box .Bool,false,false,⟨0,0,0⟩⟩

def fn : Func :=
  ⟨⟨"main","dispose"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩],.Unit,
    [slot "x",slot "y"],[],[],none,[],[],some code,none,false,⟨0,0,0⟩⟩

def program : Program := ⟨"pair",[],[],[],[],[],[fn],[],none⟩
def budget : Budget := ⟨3,1⟩
def cursor (k : Nat) : PC := ⟨⟨0,[.block ⟨code,k⟩],false,false⟩,[],k⟩

variable (a b : Nat) (x y : Bool)
def first : Store := ⟨[boxed a (bit x),boxed b (bit y)],[],[]⟩
def second : Store := ⟨[empty,boxed b (bit y)],[a],[]⟩
def finalStore : Store := ⟨[empty,empty],[b,a],[]⟩

def region : Region := fun c s =>
  (c = cursor 0 ∧ s = first a b x y) ∨
  (c = cursor 1 ∧ s = second a b y) ∨
  (c = cursor 2 ∧ s = finalStore a b)

def result : Post := fun v t => v = unit ∧ t.retired = [b,a]

theorem one : dropAt (first a b x y) ⟨0,[]⟩ = some (second a b y) := by
  simp [guard,dropAt,first,second,locate,resolve,get,patch,Store.replace,boxed,bit,Value.live,Value.owners]

theorem two : dropAt (second a b y) ⟨1,[]⟩ = some (finalStore a b) := by
  simp [guard,dropAt,second,finalStore,locate,resolve,get,patch,Store.replace,boxed,bit,Value.live,Value.owners]

theorem certificate : Rule program fn budget (region a b x y) (result a b) := by
  intro c s h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨⟨second a b y,false,none⟩,?_,rfl,.inl ⟨rfl,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩⟩
    change (do return Change.mk (← must (dropAt (first a b x y) ⟨0,[]⟩)) false none) = _
    rw [one]
    rfl
  · refine ⟨⟨finalStore a b,false,none⟩,?_,rfl,.inl ⟨rfl,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
    change (do return Change.mk (← must (dropAt (second a b y) ⟨1,[]⟩)) false none) = _
    rw [two]
    rfl
  · refine ⟨⟨finalStore a b,false,some unit⟩,rfl,rfl,
      .inr ⟨rfl,unit,rfl,?_,⟨rfl,rfl⟩⟩⟩
    simp [closed,finalStore,Store.ids,empty,unit,Value.live,Value.owners,fn,fits]

theorem allPairs (ne : a ≠ b) :
    ∃ out, drive program fn budget 34 (cursor 0) (first a b x y) = .success out ∧
      result a b out.value out.memory ∧ Correct program fn budget (cursor 0) (first a b x y) out ∧
      out.memory.retired.Perm (first a b x y).inventory ∧ out.memory.retired.Nodup := by
  apply contract (certificate a b x y) (.inl ⟨rfl,rfl⟩)
  · simp [first,Store.inventory,Store.ids,boxed,bit,Value.owners,ne]
  · decide

theorem reversed (ne : a ≠ b) :
    ¬ Rule program fn budget (region a b x y) (result b a) := by
  intro wrong
  obtain ⟨out,ran,post,_⟩ := allPairs a b x y ne
  have fuel : rank budget (cursor 0) < 34 := by decide
  obtain ⟨other,also,bad⟩ := total wrong (.inl ⟨rfl,rfl⟩) fuel
  rw [ran] at also
  cases also
  have impossible : [a,b] = [b,a] := bad.2.symm.trans post.2
  exact ne (List.cons.inj impossible).1

#print axioms reversed
#print axioms certificate
#print axioms allPairs
end Makoto.S1.Raw.Data.Example
