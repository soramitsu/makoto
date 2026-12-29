import DataCallContexts
import DataGoalSound

/-! A closed call context for two indexed mutable loans. The bounds
    checks place their actual results in distinct temporary slots. The
    sole generated row is a disequality over those slots. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Exchange
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

def span : Span := ⟨0,0,0⟩
def byte := Ty.Int .U8
def wordTy := Ty.Int .Usize
def arrayTy := Ty.Array byte 2
def dst : Place := ⟨0,[]⟩

def swap : Func :=
  ⟨⟨"@builtin","mem_swap<u8>"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.RefMut⟩],.Unit,
    [⟨.Source "x" 0,byte,false,false,span⟩,⟨.Source "y" 0,byte,false,false,span⟩],
    [],[],none,[],[],none,some (.Heap .MemSwap),false,span⟩

def loans : List Arg := [.Mut ⟨0,[.Index 1]⟩,.Mut ⟨0,[.Index 2]⟩]

def code : Block :=
  [⟨.BoundsCheck 1 (.Const (.Int "0" .Usize)) dst,0,span⟩,
   ⟨.BoundsCheck 2 (.Const (.Int "1" .Usize)) dst,1,span⟩,
   ⟨.Call none (.Fn 0) loans [],2,span⟩,
   ⟨.Return none,3,span⟩]

def caller : Func :=
  ⟨⟨"sample","exchange"⟩,true,false,false,false,[],[⟨0,.RefMut⟩],.Unit,
    [⟨.Source "xs" 0,arrayTy,false,false,span⟩,⟨.Temp 0,wordTy,false,false,span⟩,⟨.Temp 1,wordTy,false,false,span⟩],
    [],[],none,[],[],some code,none,false,span⟩

def program : Program := ⟨"sample",["main.mkt"],[],[],[],[],[swap,caller],[],none⟩
def values : List Value := [.node .array [number 7 .U8,number 9 .U8]]

def call : Point := ⟨1,2,0,loans,{cur := [none,some (.int 0),some (.int 1)]},[.bin .ne (.int 0) (.int 1)]⟩

theorem duty : duties loans = [.differ 1 2] := by decide

theorem accepted : accepts places program = true := by cbv

theorem valid [Meaning] : Point.Valid call program := by
  refine ⟨caller,swap,rfl,rfl,?_,?_,?_⟩
  · rfl
  · intro ρ _ _ t mem
    simp only [call,List.mem_singleton] at mem
    subst t
    simp [Image.int]
  · intro _ _ op h need
    change some HeapOp.MemSwap = some op at h
    cases h
    contradiction

def startStore : Store := {locals := values ++ [empty,empty]}
def firstStore : Store := {locals := values ++ [number 0 .Usize,empty], tickets := [⟨0,[],1,2,0⟩]}
def callStore : Store :=
  {locals := values ++ [number 0 .Usize,number 1 .Usize], tickets := [⟨0,[],2,2,1⟩,⟨0,[],1,2,0⟩]}

theorem admissible : Static.Admissible program caller values := by
  refine ⟨rfl,?_,?_,?_⟩
  · rintro (_|i) v d h k
    · cases h; cases k; decide
    · simp [values] at h
  · intro v h
    simp [values] at h
    subst v
    cbv
  · simp [values,Value.owners,Kind.owns,number]

theorem describes [Meaning] : call.Describes program caller callStore := by
  refine ⟨?_,(fun _ => 0),seed program [],⟨seeded,?_,?_,?_,?_⟩,?_⟩
  · rintro (_|_|_|i) t present
    · contradiction
    · change some (number 0 .Usize) ≠ some empty
      intro h; cases h
    · change some (number 1 .Usize) ≠ some empty
      intro h; cases h
    · simp [index,caller] at present
  · simp [call]
  · rintro (_|_|_|i) t h
    · contradiction
    · cases h
      refine ⟨_,_,rfl,rfl,.int (by decide),.node rfl rfl ?_⟩
      rintro (_|i) <;> simp
    · cases h
      refine ⟨_,_,rfl,rfl,.int (by decide),.node rfl rfl ?_⟩
      rintro (_|i) <;> simp
    · simp [call] at h
  · decide
  · rintro (_|_|_|i) t d ty h decl shape
    · contradiction
    · cases decl; contradiction
    · cases decl; contradiction
    · simp [caller] at decl
  · simp [call]

def cfg (n : Nat) : Config Window := ⟨⟨1,[.block ⟨code,n⟩],false,false⟩,[],n⟩
def run (b : Budget) (m : Store) := boot caller 1 m b

theorem prepared : prepare program caller values = some startStore := by cbv

theorem first (b : Budget) :
    effectAt machine engine program caller (run b startStore) (cfg 0).live.stack =
    .ok {data := run b firstStore} := by cbv

theorem second (b : Budget) :
    effectAt machine engine program caller (run b firstStore) (cfg 1).live.stack =
    .ok {data := run b callStore} := by cbv

#print axioms accepted
#print axioms valid
#print axioms describes

end Makoto.S1.Raw.Full.Calls.Separation.Exchange
