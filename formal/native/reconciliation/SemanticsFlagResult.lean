import SemanticsFlagRuns

/-! The bytes after a decoder has returned: after an instruction body and
after a throw. Both follow from the final named blocks of a run. -/
namespace NiuePay.SemanticsFlagResult
open SemanticsPending SemanticsFlagMachine SemanticsFlagMemory SemanticsFlagSimulation SemanticsFlagImage
open SemanticsFlagHeap SemanticsFlagRuns
open SemanticsMachine (Word Val Res Stop Ty apart)
open SemanticsBodies (Regs Stored)
set_option autoImplicit false
set_option maxRecDepth 65536

/-! ### Results in bytes -/

/-- The run returns 0 in a state that satisfies `post`, unless memory ran out. -/
def Ends (room : Prop) (post : State → Prop) (out : Res (Option (Val Nat) × State)) : Prop :=
  (∃ t, out = .ok (some (.int 0),t) ∧ post t) ∨ ∃ e, out = .error e ∧ (e = .exhausted ∨ e = .placement) ∧ ¬ room

theorem Ends.mono {room : Prop} {p q : State → Prop} {out : Res (Option (Val Nat) × State)}
    (h : Ends room p out) (k : ∀ t, p t → q t) : Ends room q out := by
  rcases h with ⟨t,eq,ok⟩ | no
  · exact .inl ⟨t,eq,k t ok⟩
  · exact .inr no

theorem Ends.returns {room : Prop} {p : State → Prop} {out : Res (Option (Val Nat) × State)}
    (h : Ends room p out) (enough : room) : ∃ t, out = .ok (some (.int 0),t) ∧ p t := by
  rcases h with ok | ⟨_,_,_,no⟩
  · exact ok
  · exact absurd enough no

/-- Every byte of the process outside the listed blocks is unchanged. -/
def Keeps (l : Space) (written : List Nat) (h k : Heap) : Prop :=
  ∀ x, (∃ p ∈ l.regions, Contains p x) → (∀ i ∈ written, ¬ Contains ⟨l.place i,width i⟩ x) → k x = h x

/-- The heap after an instruction body: the new registers, the number of the
last queried feature in the scratch integer, and both strings unchanged. -/
structure Called (l : Space) (h : Heap) (m : Machine) (s : Strings) (r : Regs) (n : Int) (written : List Nat)
    (t : State) : Prop where
  shows : Shows l t.heap {m with regs := r, scratch := n} s
  strings : ∀ q ∈ held m s, ∀ x, Contains q.2 x → t.heap x = h x
  owned : ∀ q, q ∈ t.objs ↔ q ∈ held m s
  keeps : Keeps l written h t.heap
  filled : (setup l h m s).room → Filled l t.heap

/-- The bytes of a string constant. -/
def spelled (text : String) : List Nat := text.toList.map Char.toNat ++ [0]

/-- The constructors of the two exceptions, in the numbering of the C union. -/
inductive Names : String → Fin 8 → Prop
  | undefined : Names "Undefined" 6
  | unpredictable : Names "Unpredictable" 7

def raised (m : Machine) (tag : Fin 8) (n : Int) : Machine := {m with pending := 1, tag := tag, scratch := n}

/-- The heap after a throw. The registers are unchanged, the exception is
pending, its record has the constructor and a unit payload, and the place of
the throw is a new string. The old strings are freed. -/
structure Threw (l : Space) (h : Heap) (m : Machine) (s : Strings) (n : Int) (kind span : String) (t : State) :
    Prop where
  state : ∃ tag new, Names kind tag ∧ new.size = (spelled span).length ∧
    Shows l t.heap (raised m tag n) ⟨new,s.payload⟩ ∧ Owns l (raised m tag n) ⟨new,s.payload⟩ ∧
    (∀ q, q ∈ t.objs ↔ q = (2,new)) ∧
    ∀ i, i < (spelled span).length → t.heap (new.base + i) = some (UInt8.ofNat ((spelled span).getD i 0))
  unit : Stored t.heap (l.place 26 + 8) 4 0
  keeps : Keeps l [10,19,26,27] h t.heap
  filled : (setup l h m s).room → Filled l t.heap

/-! ### From blocks to bytes -/

section
variable {l : Space} {base : Nat → Nat} (link : Linked l base) {h : Heap} {m : Machine} {s : Strings}
  (shows : Shows l h m s) (owns : Owns l m s) (grants : Granted l m s) {g : Gmp} (law : Lawful l g)
include link shows owns grants law

abbrev Compiled (l : Space) (g : Gmp) (name : String) (x : Word) (h : Heap) (m : Machine) (s : Strings) :=
  execute (flat l g) program steps depth name [.val (.int x)] (entryState h m s)

theorem related (name : String) (x : Word) :
    Matches (setup l h m s) (Out (setup l h m s) 0) (Run l.known name x (initial m s)) (Compiled l g name x h m s) :=
  simulation (w := setup l h m s) law program steps depth name _ _ _ _
    (.cons (.val (.int x)) .nil) (starts link shows owns grants)

theorem returned {name : String} {x : Word} {c : Blocks} (run : Run l.known name x (initial m s) = .ok (zero,c)) :
    Ends (setup l h m s).room (Sim (setup l h m s) c) (Compiled l g name x h m s) := by
  have out := related link shows owns grants law name x
  rw [run] at out
  revert out
  cases Compiled l g name x h m s with
  | error e => exact fun no => .inr ⟨e,rfl,no⟩
  | ok r =>
    obtain ⟨v,t⟩ := r
    rintro ⟨rel,sim,_⟩
    cases rel with
    | some rel =>
      cases rel
      exact .inl ⟨t,rfl,sim⟩

theorem stopped {name : String} {x : Word} (run : Run l.known name x (initial m s) = .error .aborted) :
    ∃ e, Compiled l g name x h m s = .error e ∧
      (e = .aborted ∨ (e = .exhausted ∨ e = .placement) ∧ ¬ (setup l h m s).room) := by
  have out := related link shows owns grants law name x
  rw [run] at out
  revert out
  cases Compiled l g name x h m s with
  | ok r => exact fun no => no.elim
  | error e => exact fun stop => ⟨e,rfl,stop⟩
end

section
variable {l : Space} {h : Heap} {m m' : Machine} {s : Strings} {t : State} {error : List Field} {text : Nat}
  {written : List Nat} {slots objs : List (Option Area)}
  (sim : Sim (setup l h m s) (m'.blocks error text written slots objs) t)
include sim

theorem stays_filled (whole : (setup l h m s).room) : Filled l t.heap := by
  obtain ⟨value,_,shape,each,_⟩ := sim.numbers
  have hit := block_at (m := m') (error := error) (text := text) (written := written) (slots := slots)
    (objs := objs) 19 _ rfl
  have live : Live l (m'.blocks error text written slots objs) (l.place 19) :=
    ⟨_,_,⟨0,.mpz,.big m'.scratch⟩,_,hit,List.mem_singleton.mpr rfl,rfl,rfl,rfl⟩
  obtain ⟨number,_,room⟩ := each _ live
  obtain ⟨bs,got,eq⟩ := number.alloc
  exact ⟨bs,got,eq ▸ room whole⟩

theorem keeps : Keeps l written h t.heap := fun _ live out => untouched sim live out
end

theorem strings_at {m : Machine} {s : Strings} {q : Nat × Span} (mem : q ∈ held m s) :
    ((strings s.text.size s.payload.size m.tag)[q.1]?).join = some ⟨q.2.size,1,[],true⟩ := held_at mem

theorem strings_obj {m : Machine} {s : Strings} {n : Nat} {b : Area}
    (hit : ((strings s.text.size s.payload.size m.tag)[n]?).join = some b) :
    ∃ q ∈ held m s, q.1 = n ∧ b = ⟨q.2.size,1,[],true⟩ := obj_at (m := m) (s := s) hit

theorem record_payload {m : Machine} (own : m.owns = true) :
    (⟨8,.ptr,.ref ⟨.obj 1,0⟩⟩ : Field) ∈ record m.tag.val := by
  change _ ∈ _ :: (bif m.owns then [_] else [])
  rw [own]
  exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

/-- A run that keeps the strings and the exception record. -/
theorem called {l : Space} {h : Heap} {m : Machine} {s : Strings} (grants : Granted l m s) {r : Regs} {n : Int}
    {written : List Nat} {slots : List (Option Area)} {t : State}
    (sim : Sim (setup l h m s) ((({m with regs := r, scratch := n} : Machine)).blocks (record m.tag) 0 written slots
      (strings s.text.size s.payload.size m.tag)) t) :
    Called l h m s r n written t := by
  have same : ∀ q ∈ held m s, ((({m with regs := r, scratch := n} : Machine)).blocks (record m.tag) 0 written slots
      (strings s.text.size s.payload.size m.tag)).at (.obj q.1) = some ⟨q.2.size,1,[],true⟩ :=
    fun q mem => strings_at mem
  refine ⟨?_,?_,?_,keeps sim,stays_filled sim⟩
  · refine reads sim (List.mem_cons_self ..) (grants (0,s.text) (by simp [held])) fun own => ?_
    have own : m.owns = true := own
    exact ⟨1,record_payload own,grants (1,s.payload) (by simp [held,own])⟩
  · intro q mem x seen
    exact sim.kept _ _ _ (same q mem) (grants q mem) rfl x seen
  · intro q
    constructor
    · intro mem
      obtain ⟨b,hit,at_,size⟩ := sim.made q mem
      obtain ⟨u,mem',id,rfl⟩ := strings_obj (m := m) (s := s) hit
      have place := grants u mem'
      rw [id] at place
      have base := Option.some.inj (at_.symm.trans place)
      obtain ⟨n,span⟩ := q
      obtain ⟨n',span'⟩ := u
      obtain ⟨b,z⟩ := span
      obtain ⟨b',z'⟩ := span'
      cases id
      cases base
      cases size
      exact mem'
    · intro mem
      obtain ⟨a,at_,mem'⟩ := sim.objs _ _ (same q mem)
      cases Option.some.inj ((grants q mem).symm.trans at_)
      exact mem'

theorem chars_spelled : [12,13,14,15,16,17].map chars =
    ["src/instrs64.sail:6786.8-6786.32","src/instrs64.sail:2603.8-2603.32","src/instrs64.sail:52901.8-52901.32",
      "src/instrs32.sail:45943.8-45943.32","src/instrs32.sail:45963.8-45963.36",
      "src/instrs32.sail:45966.8-45966.32"].map spelled := by decide

/-- A run that throws. `k` is the string constant with the place of the throw. -/
theorem threw {l : Space} {h : Heap} {m : Machine} {s : Strings} {kind span : String} {tag : Fin 8}
    (names : Names kind tag) {k : Nat} (str : k ∈ [12,13,14,15,16,17]) (spell : chars k = spelled span) {n : Int}
    {slots : List (Option Area)} {t : State}
    (sim : Sim (setup l h m s) ((raised m tag n).blocks (notice tag.val) 2 [10,19,26,27] slots (thrown k)) t) :
    Threw l h m s n kind span t := by
  have facts : tag.val ≠ 2 ∧ tag.val ≠ 5 := by cases names <;> decide
  have none_own : (raised m tag n).owns = false := by simp [Machine.owns,raised,facts]
  have wd : width k = (spelled span).length := by
    rw [← spell]
    exact (chars_width k (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at str ⊢
      omega)).1.symm
  have hit : ((raised m tag n).blocks (notice tag.val) 2 [10,19,26,27] slots (thrown k)).at (.obj 2) =
      some ⟨width k,16,literal k,false⟩ := rfl
  obtain ⟨a,at_,mem⟩ := sim.objs _ _ hit
  have only : ∀ q, q ∈ t.objs ↔ q = (2,⟨a,width k⟩) := by
    intro q
    constructor
    · intro mem'
      obtain ⟨b,hit',at',size⟩ := sim.made q mem'
      obtain ⟨i,⟨b',z⟩⟩ := q
      match i with
      | 0 => cases hit'
      | 1 => cases hit'
      | 2 =>
        cases Option.some.inj (hit.symm.trans hit')
        cases Option.some.inj (at_.symm.trans at')
        cases size
        rfl
      | i+3 => simp [Blocks.at,Machine.blocks,image,thrown] at hit'
    · rintro rfl
      exact mem
  have single : held (raised m tag n) ⟨⟨a,width k⟩,s.payload⟩ = [(0,⟨a,width k⟩)] := by simp [held,none_own]
  refine ⟨⟨tag,⟨a,width k⟩,names,wd,?_,?_,only,?_⟩,?_,keeps sim,stays_filled sim⟩
  · exact reads sim (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) at_ fun own => by simp [none_own] at own
  · refine ⟨?_,?_,?_,fun own => by simp [none_own] at own⟩
    · intro q hq
      rw [single] at hq
      cases List.mem_singleton.mp hq
      exact sim.positive (2,⟨a,width k⟩) mem
    · intro q hq
      rw [single] at hq
      cases List.mem_singleton.mp hq
      exact sim.clear _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
    · intro q hq
      rw [single] at hq
      cases List.mem_singleton.mp hq
      exact sim.away (2,⟨a,width k⟩) (List.mem_append_right _ mem)
  · intro i lt
    have shown := row_shown.mp (sim.holds _ _ _ hit at_)
    rw [← spell] at lt ⊢
    have which : k ∈ [12,13,14,15,16,17,23,24] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at str ⊢
      omega
    exact (byte_stored (chars_small k (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at str
      omega) i lt)).mpr (shown i lt)
  · exact (word_shown (by simp)).mp (sim.holds (.glob 26) _ _ (block_at 26 _ rfl) rfl ⟨8,.int .i32,.word 0⟩
      (List.mem_cons_self ..))

#print axioms Ends.mono
#print axioms Ends.returns
#print axioms related
#print axioms returned
#print axioms stopped
#print axioms stays_filled
#print axioms keeps
#print axioms strings_at
#print axioms strings_obj
#print axioms record_payload
#print axioms called
#print axioms chars_spelled
#print axioms threw
end NiuePay.SemanticsFlagResult
