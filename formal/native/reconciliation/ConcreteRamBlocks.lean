import ConcreteRamWrite

namespace NiuePay.ConcreteRam

/- Spans are a compression of the byte trace. Adjacent accesses in
   different host calls can occupy one span. -/
inductive Span where
  | fetch (base : Address) (n : Nat)
  | deposit (base : Address) (n value : Nat)

def runSpan (m : Memory) : Span → Memory × List Access
  | .fetch base n => (m, (readLoop m base n 0).2)
  | .deposit base n value => writeLoop m base n value

def blocks (m : Memory) : List Span → Memory × List Access
  | [] => (m,[])
  | s::rest =>
    let step := runSpan m s
    let tail := blocks step.1 rest
    (tail.1, step.2 ++ tail.2)

theorem spanReplay (m : Memory) (s : Span) :
    replay m (runSpan m s).2 = some (runSpan m s).1 := by
  cases s with
  | fetch => exact readReplay _ _ _ _
  | deposit => exact writeReplay _ _ _ _

theorem blocksReplay (m : Memory) (spans : List Span) :
    replay m (blocks m spans).2 = some (blocks m spans).1 := by
  induction spans generalizing m with
  | nil => rfl
  | cons s rest ih =>
    simp only [blocks,appendReplay,spanReplay]
    exact ih _

def empty : Memory := fun _ => 0

def recordedEvents (spans : List Span) := (blocks empty spans).2

theorem recordedReplay (spans : List Span) :
    Checked empty (recordedEvents spans) (blocks empty spans).1 :=
  (exactReplay _ _ _).mp (blocksReplay _ _)

/- The native corpus has only zero loads, all before the first store of
   the row. Encode this observed value independently of the running RAM. -/
def encodedSpan : Span → List Access
  | .fetch base n => readTrace empty base n
  | .deposit base n x => writeTrace base n x

def ordered : Bool → List Span → Bool
  | _, [] => true
  | true, .fetch _ _ :: _ => false
  | false, .fetch _ _ :: rest => ordered false rest
  | _, .deposit _ _ _ :: rest => ordered true rest

theorem decodeOrder (spans : List Span) (m : Memory) (stored : Bool)
    (start : stored = false → m = empty) (good : ordered stored spans = true) :
    spans.flatMap encodedSpan = (blocks m spans).2 := by
  induction spans generalizing stored m with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | fetch a n =>
      cases stored
      · have e := start rfl
        subst m
        simp only [List.flatMap_cons, encodedSpan, blocks, runSpan, readOrder]
        rw [ih empty false (by simp) good]
      · contradiction
    | deposit a n x =>
      simp only [List.flatMap_cons, encodedSpan, blocks, runSpan, writeOrder]
      exact congrArg (List.append _) (ih _ true (by simp) good)

theorem nativeReplay (spans : List Span) (good : ordered false spans = true) :
    Checked empty (spans.flatMap encodedSpan) (blocks empty spans).1 := by
  rw [decodeOrder spans empty false (by simp) good]
  exact recordedReplay _

#print axioms decodeOrder
#print axioms nativeReplay
#print axioms spanReplay
#print axioms blocksReplay
#print axioms recordedReplay
end NiuePay.ConcreteRam
