import WindowsWorkerSlot

/-! Reservation, publication and reclamation over any finite sequence of
    lock acquisitions for one spawned identity. Other identities may act
    between these observations. A pending join need never be collected. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type}

inductive Run : Slot V → List (Event V × Effect V) → Slot V → Prop where
  | nil (s) : Run s [] s
  | cons {s a t e xs u} : step s a = some (t,e) → Run t xs u → Run s ((a,e)::xs) u

variable {s t : Slot V} {p : Phase V} {debt : Option (Nat × V)}
  {xs : List (Event V × Effect V)}

private theorem append {r m z : Records V} {es fs : List (Command V × Reply V)}
    (a : History r es m) (b : History m fs z) : History r (es ++ fs) z := by
  induction a with
  | nil => exact b
  | step h _ ih => exact .step h (ih b)

private theorem link {A : Type} {x y z u v : List A}
    (one : x = y ++ z) (more : z ++ u = v) : x ++ u = y ++ v := by
  rw [one,List.append_assoc,more]

theorem replay (h : Match s p debt) (run : Run s xs t) :
    ∃ q due log, Match t q due ∧ History (fields p) log (fields q) ∧
      log.map Prod.fst = xs.flatMap (fun x => (project x.1).toList) ∧
      debt.toList ++ log.filterMap (fun x => sent x.2) =
        xs.flatMap (fun x => (copied x.2).toList) ++ due.toList ∧
      (stored s).toList ++ xs.flatMap (fun x => (produced x.1).toList) =
        xs.flatMap (fun x => (removed x.2).toList) ++ (stored t).toList := by
  induction run generalizing p debt with
  | nil => exact ⟨_,_,[],h,.nil _,by simp⟩
  | cons go _ ih =>
    obtain ⟨mid,owed,first,m,one,act,send,buf⟩ := simulate h go
    obtain ⟨q,due,rest,f,last,acts,sends,bufs⟩ := ih m
    refine ⟨q,due,first ++ rest,f,append one last,?_,?_,?_⟩
    · simp [act,acts]
    · simpa only [List.filterMap_append,List.flatMap_cons,List.append_assoc] using
        link send sends
    · simpa only [List.flatMap_cons,List.append_assoc] using link buf bufs

def Settled (i : Nat) (xs : List (Event V × Effect V)) : Prop :=
  ∃ log, History (fields (.live i)) log (fields .gone) ∧
    log.map Prod.fst = xs.flatMap (fun x => (project x.1).toList) ∧
    log.filterMap (fun x => sent x.2) = xs.flatMap (fun x => (copied x.2).toList) ∧
    xs.flatMap (fun x => (produced x.1).toList) = xs.flatMap (fun x => (removed x.2).toList) ∧
    (log.map (fun x => consumes x.1)).sum = 1 ∧
    (log.map (fun x => finishes x.1)).sum = 1 ∧ (log.map releases).sum = 1

/-- When the node has left the list there is no deferred delivery and no
    stored result. Every value published was assigned to one disposer.
    Exactly one finish and one consumption occurred, in either order. -/
theorem reaped {i : Nat} (run : Run (some {owner := some i}) xs none) :
    Settled i xs := by
  obtain ⟨q,due,log,h,steps,act,send,buf⟩ := replay (.live i) run
  cases h
  obtain ⟨last,eq,a,b,c⟩ := conservation steps
  cases last <;> simp [fields] at eq
  refine ⟨log,steps,act,?_,?_,?_⟩
  · simpa using send
  · simpa [stored] using buf
  · simpa [right,pending,custody] using And.intro a (And.intro b c)

#print axioms replay
#print axioms reaped
end Makoto.S1.Cooperative.Lifecycle.Windows
