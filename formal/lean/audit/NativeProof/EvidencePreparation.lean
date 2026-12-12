import audit.NativeProof.EvidenceWire

/-! The certificate profile chooses the interpretation of the goal. The
original replay base, obligation ID and statement digest remain unchanged.
Preparation functions are supplied by the verifier and may decline. -/
namespace NativeProof.EvidencePreparation
open EvidenceSource EvidenceReplay EvidenceWire

inductive Mode where
  | original | prepared | halves | push | host | ctor | guarded | records | finite | equality | sequences
  deriving DecidableEq

/-- Only a rules-2 package can select a preparation. Every specialized
certificate must explicitly request its preparation. -/
def select (expected actual : String) (flag : Bool) : Option Mode :=
  if expected = profile4 then
    if actual = contiguous ∧ flag then some .halves
    else if actual = guardedPush ∧ flag then some .push
    else if actual = hostEquality ∧ flag then some .host
    else if actual = closedConstructor ∧ flag then some .ctor
    else if actual = guardedData ∧ flag then some .guarded
    else if actual = recordCases ∧ flag then some .records
    else if actual = finiteCollections ∧ flag then some .finite
    else if actual = constructorEquality ∧ flag then some .equality
    else if actual = recordSequences ∧ flag then some .sequences
    else if actual = expected then some (if flag then .prepared else .original)
    else none
  else if expected = profile ∧ actual = expected ∧ !flag then some .original
  else none

theorem selected (p q : String) (flag : Bool) :
    (select p q flag = some .halves ↔ p = profile4 ∧ q = contiguous ∧ flag = true) ∧
    (select p q flag = some .push ↔ p = profile4 ∧ q = guardedPush ∧ flag = true) ∧
    (select p q flag = some .host ↔ p = profile4 ∧ q = hostEquality ∧ flag = true) ∧
    (select p q flag = some .ctor ↔ p = profile4 ∧ q = closedConstructor ∧ flag = true) ∧
    (select p q flag = some .guarded ↔ p = profile4 ∧ q = guardedData ∧ flag = true) ∧
    (select p q flag = some .records ↔ p = profile4 ∧ q = recordCases ∧ flag = true) ∧
    (select p q flag = some .finite ↔ p = profile4 ∧ q = finiteCollections ∧ flag = true) ∧
    (select p q flag = some .equality ↔ p = profile4 ∧ q = constructorEquality ∧ flag = true) ∧
    (select p q flag = some .sequences ↔ p = profile4 ∧ q = recordSequences ∧ flag = true) ∧
    (select p q flag = some .prepared ↔ p = profile4 ∧ q = profile4 ∧ flag = true) ∧
    (select p q flag = some .original ↔ (p = profile ∨ p = profile4) ∧ q = p ∧ flag = false) := by
  have hc : contiguous ≠ profile4 := by decide
  have hp : guardedPush ≠ profile4 := by decide
  have hh : hostEquality ≠ profile4 := by decide
  have cp : contiguous ≠ guardedPush := by decide
  have ch : contiguous ≠ hostEquality := by decide
  have ph : guardedPush ≠ hostEquality := by decide
  have hk : closedConstructor ≠ profile4 := by decide
  have ck : contiguous ≠ closedConstructor := by decide
  have pk : guardedPush ≠ closedConstructor := by decide
  have ek : hostEquality ≠ closedConstructor := by decide
  have dg : guardedData ≠ profile4 := by decide
  have cg : contiguous ≠ guardedData := by decide
  have pg : guardedPush ≠ guardedData := by decide
  have eg : hostEquality ≠ guardedData := by decide
  have kg : closedConstructor ≠ guardedData := by decide
  have dr : recordCases ≠ profile4 := by decide
  have df : finiteCollections ≠ profile4 := by decide
  have cr : contiguous ≠ recordCases := by decide
  have cf : contiguous ≠ finiteCollections := by decide
  have pr : guardedPush ≠ recordCases := by decide
  have pf : guardedPush ≠ finiteCollections := by decide
  have er : hostEquality ≠ recordCases := by decide
  have ef : hostEquality ≠ finiteCollections := by decide
  have kr : closedConstructor ≠ recordCases := by decide
  have kf : closedConstructor ≠ finiteCollections := by decide
  have gr : guardedData ≠ recordCases := by decide
  have gf : guardedData ≠ finiteCollections := by decide
  have rf : recordCases ≠ finiteCollections := by decide
  have dq : constructorEquality ≠ profile4 := by decide
  have cq : contiguous ≠ constructorEquality := by decide
  have pq : guardedPush ≠ constructorEquality := by decide
  have eq : hostEquality ≠ constructorEquality := by decide
  have kq : closedConstructor ≠ constructorEquality := by decide
  have gq : guardedData ≠ constructorEquality := by decide
  have rq : recordCases ≠ constructorEquality := by decide
  have fq : finiteCollections ≠ constructorEquality := by decide
  have ds : recordSequences ≠ profile4 := by decide
  have cs : contiguous ≠ recordSequences := by decide
  have ps : guardedPush ≠ recordSequences := by decide
  have es : hostEquality ≠ recordSequences := by decide
  have ks : closedConstructor ≠ recordSequences := by decide
  have gs : guardedData ≠ recordSequences := by decide
  have rs : recordCases ≠ recordSequences := by decide
  have fs : finiteCollections ≠ recordSequences := by decide
  have qs : constructorEquality ≠ recordSequences := by decide
  cases flag <;> by_cases rule : p = profile4
  · simp [select,rule]
  · by_cases legacy : p = profile <;> simp [select,rule,legacy]
  · by_cases halves : q = contiguous
    · subst q
      simp [select,rule,hc,cp,ch,ck,cg,cr,cf,cq,cs]
    by_cases push : q = guardedPush
    · subst q
      simp [select,rule,halves,hp,ph,pk,pg,pr,pf,pq,ps]
    by_cases host : q = hostEquality
    · subst q
      simp [select,rule,halves,push,hh,ek,eg,er,ef,eq,es]
    by_cases ctor : q = closedConstructor
    · subst q
      simp [select,rule,halves,push,host,hk,kg,kr,kf,kq,ks]
    by_cases joined : q = guardedData
    · subst q
      simp [select,rule,halves,push,host,ctor,dg,gr,gf,gq,gs]
    by_cases records : q = recordCases
    · subst q
      simp [select,rule,halves,push,host,ctor,joined,dr,rf,rq,rs]
    by_cases finite : q = finiteCollections
    · subst q
      simp [select,rule,halves,push,host,ctor,joined,records,df,fq,fs]
    by_cases equality : q = constructorEquality
    · subst q
      simp [select,rule,halves,push,host,ctor,joined,records,finite,dq,qs]
    by_cases sequences : q = recordSequences
    · subst q
      simp [select,rule,halves,push,host,ctor,joined,records,finite,equality,ds]
    simp [select,rule,halves,push,host,ctor,joined,records,finite,equality,sequences]
  · simp [select,rule]

structure Prepare (G : Type) where
  normal : G → Option G
  adjacent : G → Option G
  push : G → Option G
  host : G → Option G
  ctor : G → Option G
  guarded : G → Option G
  records : G → Option G
  finite : G → Option G
  equality : G → Option G
  sequences : G → Option G

def target (p : Prepare G) (g : G) : Mode → Option G
  | .original => some g
  | .prepared => p.normal g
  | .halves => p.adjacent g
  | .push => p.push g
  | .host => p.host g
  | .ctor => p.ctor g
  | .guarded => p.guarded g
  | .records => p.records g
  | .finite => p.finite g
  | .equality => p.equality g
  | .sequences => p.sequences g

/-- Model successful replay. The post-routing checker still compares all
four fields, canonical bytes, branch counts and arithmetic witnesses. -/
def replay (read : Bytes → Option Cert) (p : Prepare G) (r : Regenerate G)
    (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) (bytes : Bytes) : Option Unit := do
  let c ← read bytes
  let m ← select e.profile c.profile c.prepared
  let goal ← target p g m
  accept read canonical r kernel {e with profile := c.profile} goal bytes

theorem routed (read : Bytes → Option Cert) (p : Prepare G) (r : Regenerate G)
    (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) (bytes : Bytes)
    (ok : replay read p r kernel e g bytes = some ()) :
    ∃ c : Cert, ∃ m goal bs, select e.profile c.profile c.prepared = some m ∧ target p g m = some goal ∧
      c.base = e.base ∧ c.id = e.id ∧ c.goal = e.goal ∧
      Accepted read canonical r kernel {e with profile := c.profile} goal bytes c bs := by
  simp only [replay, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨c,decoded,m,route,goal,prepared,ok⟩ := ok
  obtain ⟨other,bs,checked⟩ := accepted _ _ _ _ _ _ _ ok
  have same : c = other := Option.some.inj (decoded.symm.trans checked.decoded)
  subst other
  have base := congrArg Expected.base checked.identity
  have id := congrArg Expected.id checked.identity
  have statement := congrArg Expected.goal checked.identity
  exact ⟨c,m,goal,bs,route,prepared,base,id,statement,checked⟩

end NativeProof.EvidencePreparation
