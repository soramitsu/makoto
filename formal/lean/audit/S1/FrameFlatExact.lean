import FrameFlatStorage
import FrameRawEventWords

/-! The machine with counted blocks gives the verdict and the statement
    count of the source-value driver. This holds for every heap in which the
    host's arrays stand, every choice of new blocks and every allowance of
    passes from the bound of the driver on. The machine needs fewer passes
    than the driver, so a smaller allowance can end the two differently. -/

namespace NativeProof.Frames.Flat
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory (Heap Slot File Keeps)
open Vector (Allocator)
open RuntimeRefinement RuntimeMachine
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

local notation "vals" => Storage.Memory.values

def look (h : Heap) (u : Point File) : Point Slots := ⟨u.fn,u.pc,vals h u.slots,u.link⟩

inductive Reads : Stored → Plain → Prop where
  | active {h : Heap} {n : Nat} {frames : List (Point File)} :
      Reads ⟨h,.active n frames⟩ ⟨(),.active n (frames.map (look h))⟩
  | returned {h : Heap} {n : Nat} {x : Slot} {v : Value} {s : File}
      (seen : x.contents h = some v) :
      Reads ⟨h,.returned n x s⟩ ⟨(),.returned n v (vals h s)⟩

variable {a : Allocator} {host : List Nat} {p : Program} {fs : Signatures} {f : TypedFn}
    {h h' : Heap} {s : File} {rest : List (Point File)} {l : Cursor.Link} {x : Slot} {v : Value}
    {m id pc fuel more ticks : Nat} {code' : List Word} {w : Stored} {u : Plain}

theorem still (safe : Keeps (around host (rest.map Point.slots)) h h') :
    rest.map (look h') = rest.map (look h) := by
  apply List.map_congr_left
  intro u mem
  simp only [look,waiting safe (List.mem_map_of_mem mem)]

theorem resumed (seen : x.contents h = some v) (l : Cursor.Link) :
    Both Reads (resume (blocks a host) h m s l rest x)
      (resume values () m (vals h s) l (rest.map (look h)) v) := by
  rcases l with ⟨size,_|r⟩
  · cases rest <;> exact .some (.returned seen)
  · cases rest with
    | nil => exact .none
    | cons caller rest =>
      simp only [resume,List.map_cons,look]
      show Both Reads (((blocks a host).settle s caller.slots r.writeback r.dst x).bind _)
        ((settle (vals h s) (vals h caller.slots) r.writeback r.dst v).bind _)
      rcases (settled (a := a) (host := host) seen s caller.slots r.writeback r.dst).split with
        ⟨l,r⟩ | ⟨t,u,l,r,same⟩
      · rw [l,r]
        exact .none
      have same : vals h t = u := same
      subst same
      rw [l,r]
      exact .some (Reads.active (h := h) (n := m) (frames := {caller with slots := t} :: rest))

theorem stated (a : Allocator) (host : List Nat) (p : Program) (c : List Word) (h : Heap)
    (m id pc : Nat) (s : File) (l : Cursor.Link) (rest : List (Point File)) (stmt : TStmt) :
    Both Reads (statement (blocks a host) p c h m id pc s l rest stmt)
      (statement values p c () m id pc (vals h s) l (rest.map (look h)) stmt) := by
  have inside (stmt : TStmt) : Both Reads
      (((blocks a host).plain h (rest.map Point.slots) s stmt).bind fun p =>
        some ⟨p.1,.active m (⟨id,pc,p.2,l⟩ :: rest)⟩)
      (((plain (vals h s) stmt).map fun t => ((),t)).bind fun p =>
        some ⟨p.1,.active m (⟨id,pc,p.2,l⟩ :: rest.map (look h))⟩) := by
    show Both Reads ((exec a host h (rest.map Point.slots) s stmt).bind _) _
    rcases (carried a host h (rest.map Point.slots) s stmt).split with ⟨l,r⟩ | ⟨q,t,l,r,same,safe⟩
    · rw [l,r]
      exact .none
    subst same
    rw [l,r]
    simp only [Option.bind_some,Option.map_some]
    rw [← still safe]
    exact .some (Reads.active (h := q.1) (n := m) (frames := ⟨id,pc,q.2,_⟩ :: rest))
  cases stmt with
  | letv => exact inside _
  | assign => exact inside _
  | bounds => exact inside _
  | loop => exact .some (Reads.active (h := h) (n := m) (frames := ⟨id,pc,s,l⟩ :: rest))
  | ret o =>
    simp only [statement]
    show Both Reads ((fetch s o).bind _) ((o.typed (read (vals h s))).bind _)
    rcases (fetched h s o).split with ⟨l,r⟩ | ⟨x,v,l,r,seen⟩
    · rw [l,r]
      exact .none
    · rw [l,r]
      exact resumed seen _
  | branch o yes no =>
    simp only [statement,blocks,values]
    cases c[pc]? with
    | none => exact .none
    | some w =>
      cases w with
      | target other =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases Cursor.flag (vals h s) o with
        | none => exact .none
        | some b =>
          exact .some (Reads.active (h := h) (n := m)
            (frames := ⟨id,if b then pc+1 else other,s,l⟩ :: rest))
      | _ => exact .none
  | call d callee args =>
    simp only [statement]
    cases p callee with
    | none => exact .none
    | some g =>
      by_cases arity : args.length = g.signature.params.length
      · simp only [guard,arity,if_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        show Both Reads ((lend s 0 args).bind _)
          (((Cursor.bind (vals h s) 0 args).map fun b => (b.slots,b.params,b.roots)).bind _)
        rcases (lent h s 0 args).split with ⟨l,r⟩ | ⟨q,t,l,r,ok⟩
        · rw [l,r]
          exact .none
        · rw [l,r]
          rcases q with ⟨left,xs,roots⟩
          rcases t with ⟨slots,vs,roots'⟩
          obtain ⟨same,seen,eq⟩ := ok
          simp only at same seen eq
          subst same eq
          have len : xs.length = vs.length := by simpa using congrArg List.length seen
          by_cases fits : vs.length ≤ g.locals.length
          · by_cases room : rest.length + 1 < maxDepth
            · simp only [len,fits,room,List.length_map,if_true,Option.bind_some,values,blocks]
              rw [← filled seen]
              exact .some (Reads.active (h := h) (n := m)
                (frames := ⟨callee,0,fresh g.locals.length xs,⟨vs.length,some ⟨d,roots⟩⟩⟩ ::
                  ⟨id,pc,left,_⟩ :: rest))
            · simp only [len,fits,room,List.length_map,if_true,if_false,Option.bind_some]
              exact .none
          · simp only [len,fits,if_false,Option.bind_some]
            exact .none
      · simp only [guard,arity,if_false,Option.bind_eq_bind,Option.bind_some]
        exact .none

theorem stepped (a : Allocator) (host : List Nat) (p : Program) (rel : Reads w u) :
    Both Reads (step (blocks a host) p w) (step values p u) := by
  cases rel with
  | returned => exact .none
  | @active h n frames =>
    cases frames with
    | nil => exact .none
    | cons top rest =>
      rcases top with ⟨id,pc,s,l⟩
      simp only [step,List.map_cons,look]
      cases p id with
      | none => exact .none
      | some f =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases (code f)[pc]? with
        | none => exact .none
        | some word =>
          cases word with
          | target | slot | fin => exact .none
          | jump t => exact .some (Reads.active (h := h) (n := n) (frames := ⟨id,t,s,l⟩ :: rest))
          | top =>
            simp only [pass]
            cases RuntimeEntry.step n maxSteps with
            | none => exact .none
            | some m =>
              exact .some (Reads.active (h := h) (n := m) (frames := ⟨id,pc+2,s,l⟩ :: rest))
          | run stmt =>
            simp only [pass]
            cases RuntimeEntry.step n maxSteps with
            | none => exact .none
            | some m => exact stated a host p (code f) h m id (pc+1) s l rest stmt
          | test o =>
            simp only [pass,blocks,values]
            cases Cursor.flag (vals h s) o with
            | none => exact .none
            | some b =>
              simp only [Option.bind_eq_bind,Option.bind_some]
              cases (code f)[pc+1]? with
              | none => exact .none
              | some w =>
                cases w with
                | target out =>
                  exact .some (Reads.active (h := h) (n := n)
                    (frames := ⟨id,if b then pc+2 else out,s,l⟩ :: rest))
                | _ => exact .none

theorem ran (a : Allocator) (host : List Nat) (p : Program) (fuel : Nat) (rel : Reads w u) :
    Both Reads (run (blocks a host) p fuel w) (run values p fuel u) := by
  induction fuel generalizing w u with
  | zero =>
    cases rel with
    | active => exact .none
    | returned seen => exact .some (.returned seen)
  | succ fuel ih =>
    cases rel with
    | returned seen => exact .some (.returned seen)
    | active =>
      simp only [run]
      rename_i h n frames
      rcases (stepped a host p (Reads.active (h := h) (n := n) (frames := frames))).split with
        ⟨l,r⟩ | ⟨w,u,l,r,next⟩
      · rw [l,r]
        exact .none
      · rw [l,r]
        exact ih next

/-- The end of a run in terms of the driver, for any function of the
    program: the statement count, the result and the final value of every
    parameter. -/
theorem finals {args : List Value} (checked : Raw.Checked p fs) (target : p id = some f)
    (safe : Raw.Safe fs (Cursor.start f args)) (rel : Reads w (enter id f args))
    (enough : Cursor.budget ≤ more) :
    Both (fun (z : Stored) (r : Nat × Value × Slots) =>
        ∃ s, r.2.2 = Cursor.truncate (vals z.heap s) args.length ∧
          ∃ x, z.state = .returned r.1 x s ∧ x.contents z.heap = some r.2.1)
      (run (blocks a host) p more w) (Cursor.execute p Cursor.budget (Cursor.start f args)) := by
  obtain ⟨few,within,ends⟩ := executed checked target safe
  have last := ends more (Nat.le_trans within enough)
  have both := ran a host p more rel
  generalize run (blocks a host) p more w = r at both ⊢
  generalize run values p more (enter id f args) = q at last both
  cases answer : Cursor.execute p Cursor.budget (Cursor.start f args) with
  | none =>
    rw [answer] at last
    cases (show q = none from last)
    cases both
    exact .none
  | some out =>
    rw [answer] at last
    rcases out with ⟨n,v,fin⟩
    obtain ⟨t,cut,eq⟩ := last
    subst eq
    cases both with
    | some ok =>
      cases ok with
      | returned seen => exact .some ⟨_,cut,_,rfl,seen⟩

/-! The entry of the arithmetic checker. The host has put both arrays into
    blocks and keeps holding them. -/

def Holds (h : Heap) (x y : Nat) (c w : List Nat) : Prop :=
  h.shared x = .words c ∧ h.shared y = .words w

def begin (id : Nat) (f : TypedFn) (h : Heap) (x y n : Nat) : Stored :=
  ⟨h,.active 0 [⟨id,0,fresh f.locals.length [.shared x,.shared y,.val (.number .size n)],⟨3,none⟩⟩]⟩

def answer : Stored → Option (Nat × Bool)
  | ⟨h,.returned n x _⟩ => match x.contents h with
    | some (.flag b) => some (n,b)
    | _ => none
  | _ => none

/-- What the interpreter returns for one call within an allowance. -/
def verdict (a : Allocator) (host : List Nat) (p : Program) (fuel id : Nat) (f : TypedFn)
    (h : Heap) (x y n : Nat) : Option (Nat × Bool) :=
  (run (blocks a host) p fuel (begin id f h x y n)).bind answer

variable {c ws : List Nat} {n b d : Nat} {yes : Bool} {calls : Calls}

theorem begun (holds : Holds h b d c ws) : Reads (begin id f h b d n) (enter id f (params c ws n)) := by
  have seen : [Slot.shared b,.shared d,.val (.number .size n)].map (Slot.contents h) =
      (params c ws n).map some := by
    simp [Slot.contents,holds.1,holds.2,params]
  have same := filled seen f.locals.length
  unfold enter begin
  rw [← same]
  exact Reads.active

theorem exact (a : Allocator) (host : List Nat) (checked : Raw.Checked p fs)
    (target : p id = some f) (sig : f.signature.params = Admission.signature)
    (ok : Raw.Events.Words c ws n) (holds : Holds h b d c ws) (enough : Cursor.budget ≤ more) :
    verdict a host p more id f h b d n =
      Raw.verdict p Cursor.budget (Storage.start f (params c ws n)) := by
  have safe := Raw.Events.ready (checked _ _ target).2 sig ok
  rw [Raw.execution checked safe,Storage.initial]
  rw [Storage.initial] at safe
  have both := finals (a := a) (host := host) checked target safe (begun holds) enough
  unfold verdict
  rcases both.split with ⟨l,r⟩ | ⟨z,out,l,r,s,_,x,state,seen⟩
  · rw [l,r]
    rfl
  rw [l,r]
  rcases z with ⟨h',st⟩
  rcases out with ⟨t,v,fin⟩
  simp only at state seen
  subst state
  cases v <;> simp_all [answer,Raw.outcome]

/-- A verdict within any allowance is the verdict at the bound. -/
theorem settledBy (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (ok : Raw.Events.Words c ws n)
    (holds : Holds h b d c ws)
    (hit : verdict a host p fuel id f h b d n = some (ticks,yes)) :
    Raw.verdict p Cursor.budget (Storage.start f (params c ws n)) = some (ticks,yes) := by
  rw [← exact a host checked target sig ok holds (Nat.le_add_left Cursor.budget fuel)]
  obtain ⟨w,done,out⟩ := Option.bind_eq_some_iff.mp hit
  exact Option.bind_eq_some_iff.mpr ⟨w,longer done _,out⟩

/-- Neither the blocks that are chosen nor the heap or its other holders
    can change the outcome. -/
theorem independent {a' : Allocator} {host' : List Nat} {g : Heap} {b' d' : Nat}
    (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (ok : Raw.Events.Words c ws n)
    (one : Holds h b d c ws) (two : Holds g b' d' c ws) :
    verdict a host p Cursor.budget id f h b d n = verdict a' host' p Cursor.budget id f g b' d' n := by
  rw [exact a host checked target sig ok one (Nat.le_refl _),
    exact a' host' checked target sig ok two (Nat.le_refl _)]

theorem report (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (ok : Raw.Events.Words c ws n)
    (holds : Holds h b d c ws)
    (hit : verdict a host p fuel id f h b d n = some (ticks,yes)) :
    ∃ r, invoke p (2*maxSteps+1) maxDepth maxSteps id (params c ws n) none = some r ∧
      r.verdict = yes ∧ r.steps = ticks := by
  have raw := settledBy checked target sig ok holds hit
  obtain ⟨_,_,_,_,path⟩ :=
    (Raw.Events.wordResult h checked (checked _ _ target).2 sig ok).mp raw
  exact Raw.Events.report checked target sig ok path

def Agrees (p : Program) (id : Nat) (f : TypedFn) (calls : Calls) : Prop :=
  ∀ c ws n, calls c ws n (.ok (.returned (.bool true))) →
    Raw.Events.Words c ws n ∧ ∃ a host h b d fuel ticks, Holds h b d c ws ∧
      verdict a host p fuel id f h b d n = some (ticks,true)

theorem refines (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (all : Agrees p id f calls) :
    Refines p id calls := by
  intro c ws n called
  obtain ⟨ok,_,_,_,_,_,_,_,holds,hit⟩ := all c ws n called
  obtain ⟨r,result,verdict,_⟩ := report checked target sig ok holds hit
  exact ⟨_,_,_,r,result,verdict⟩

/-- A heap in which both arrays stand. -/
def supply (c ws : List Nat) : Heap :=
  ⟨fun i => .words (if i = 1 then c else ws),fun _ => .flag false⟩

theorem supplied (c ws : List Nat) : Holds (supply c ws) 1 2 c ws := ⟨rfl,rfl⟩

def evaluate (p : Program) (id : Nat) (f : TypedFn) (c ws : List Nat) (n : Nat) :
    Option (Nat × Bool) :=
  verdict Vector.available [1,2] p Cursor.budget id f (supply c ws) 1 2 n

theorem compare (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (ok : Raw.Events.Words c ws n) :
    evaluate p id f c ws n = Raw.verdict p Cursor.budget (Storage.start f (params c ws n)) :=
  exact _ _ checked target sig ok (supplied c ws) (Nat.le_refl _)

def tested (p : Program) (id : Nat) (f : TypedFn) (calls : Calls) : Prop :=
  ∀ c ws n, Admission.Generated c ws n → calls c ws n (.ok (.returned (.bool true))) →
    ∃ a host h b d fuel ticks, Holds h b d c ws ∧
      verdict a host p fuel id f h b d n = some (ticks,true)

theorem criterion (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) :
    tested p id f calls ↔ Raw.covered p f calls := by
  rw [Raw.bounded checked (checked _ _ target).2 sig]
  constructor
  · intro all c ws n made called
    obtain ⟨_,_,_,_,_,_,ticks,holds,hit⟩ := all c ws n made called
    exact ⟨ticks,settledBy checked target sig (Raw.Events.words made) holds hit⟩
  · intro all c ws n made called
    obtain ⟨ticks,hit⟩ := all c ws n made called
    exact ⟨Vector.available,[1,2],supply c ws,1,2,Cursor.budget,ticks,supplied c ws,
      (compare checked target sig (Raw.Events.words made)).trans hit⟩

run_cmd do
  checkNativeProofAxioms ``stepped
  checkNativeProofAxioms ``finals
  checkNativeProofAxioms ``exact
  checkNativeProofAxioms ``independent
  checkNativeProofAxioms ``report
  checkNativeProofAxioms ``refines
  checkNativeProofAxioms ``criterion

end NativeProof.Frames.Flat
