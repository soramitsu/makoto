import PreparedCrcCall

namespace Norito.Release.PreparedCrcReturn
open SpanHeap

abbrev View := FrameSuccess.Mem
abbrev Memory := CrcCopy.Mem

/-- The writer observes offsets from dst. The callee uses absolute addresses. -/
def physical (dst : W) (m : View) : Memory := fun p => m (BitVec.ofInt 64 p-dst)

def initial (q : PreparedFrame.Request) (h : Heap) :=
  PreparedFrame.relative (PreparedSeal.address (PreparedFrame.payload q h).after) q.dst

def visible (out : W) (sp : Int) (j : W) : Bool :=
  decide (((out+j).toNat:Int)<sp-32 ∨ sp≤((out+j).toNat:Int))

def privateStack (q : PreparedFrame.Request) (sp : Int) :=
  (q.dst.toNat:Int)+q.cap.toNat≤sp-32 ∨ sp≤(q.dst.toNat:Int)

theorem entered (out : W) (m : View) (sp : Int) :
    FrameSuccess.observe out (visible out sp) m (physical out m) = m := by
  funext j
  unfold FrameSuccess.observe physical
  split
  · congr 1
    rw [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  · rfl

private theorem privateAt (out cap : W) (sp : Int)
    (mapped : out.toNat+cap.toNat<2^64)
    (privateLoan : (out.toNat:Int)+cap.toNat≤sp-32 ∨ sp≤(out.toNat:Int))
    (j : W) (bound : j.toNat<cap.toNat) :
    CrcCopy.outside ((out+j).toNat:Int) (sp-32) 32 := by
  rw [BitVec.toNat_add_of_lt (by omega)]
  unfold CrcCopy.outside
  omega

theorem loanVisible (q : PreparedFrame.Request) (sp : Int)
    (mapped : q.dst.toNat+q.cap.toNat<2^64) (stack : privateStack q sp) :
    ∀ j : W, j.toNat<q.cap.toNat → visible q.dst sp j=true := by
  intro j bound
  apply decide_eq_true
  simpa only [CrcCopy.outside,Int.sub_add_cancel] using privateAt q.dst q.cap sp mapped stack j bound

theorem window (q : PreparedFrame.Request) (h : Heap) (sp : Int)
    (mapped : q.dst.toNat+q.cap.toNat<2^64) (schema : PreparedSeal.ready q.dst q.cap q.schema 16)
    (yes : PreparedFrame.admitted q h) (stack : privateStack q sp)
    (a : PreparedCrcCall.Registers) (site : PreparedCrcCall.captured q h=some a) :
    let src : Int := a.x1.toNat
    (0≤src ∧ src+a.x2.toNat<2^64) ∧ (src+a.x2.toNat≤sp-32 ∨ sp≤src) := by
  obtain ⟨regs,here,_,ptr,count⟩ := PreparedCrcCall.arguments q h mapped schema yes
  have same : regs=a := Option.some.inj (here.symm.trans site)
  subst regs
  have cap := (PreparedCrcCall.sizes q h yes).2.1
  dsimp only
  unfold privateStack at stack
  omega

/-- The only values supplied to the resumed writer are the physical result register
    and observable memory at the one decoded CRC call. -/
def resumed (dst : W) (sp : Int) (ret : W) (after : Memory) (m : View) : W × View :=
  (ret,FrameSuccess.observe dst (visible dst sp) m after)

/-- A normal return of the concrete helper on X1 and X2 discharges the frame trace.
    The proof reconstructs the call record, including the whole stack visibility mask. -/
theorem fromReturn (q : PreparedFrame.Request) (h : Heap) (sp : Int)
    (mapped : q.dst.toNat+q.cap.toNat<2^64) (schema : PreparedSeal.ready q.dst q.cap q.schema 16)
    (yes : PreparedFrame.admitted q h) (stack : privateStack q sp)
    (a : PreparedCrcCall.Registers) (site : PreparedCrcCall.captured q h = some a)
    (ret : W) (after : Memory)
    (run : CrcCopyResult.Run (physical q.dst (initial q h)) a.x1.toNat none a.x2.toNat
      (sp-32) 32 ret after) :
    PreparedFrame.traced q h (resumed q.dst sp ret after) := by
  obtain ⟨regs,here,_,ptr,count⟩ := PreparedCrcCall.arguments q h mapped schema yes
  have same : regs=a := Option.some.inj (here.symm.trans site)
  subst regs
  dsimp [privateStack] at stack
  let d := PreparedFrame.dataBytes q h
  let p := (EncoderStart.cursor 1 q.alignment).toNat
  let n := (PreparedFrame.payload q h).next.toNat
  let xs := PreparedFrame.payloadBytes q h
  have capLen : xs.length=q.cap.toNat := by simp [xs,PreparedFrame.payloadBytes,PreparedFrame.bytes]
  obtain ⟨span,within,_,_,_⟩ := PreparedCrcCall.sizes q h yes
  change n=p+(PreparedFrame.sourceData q h).length at span
  have cap : n≤q.cap.toNat := by omega
  have dlen : d.length=(PreparedFrame.sourceData q h).length := by
    change ((xs.drop p).take (n-p)).length = _
    simp only [List.length_take,List.length_drop, capLen]
    omega
  have ready (j : W) (bound : j.toNat<q.cap.toNat) := privateAt q.dst q.cap sp mapped stack j bound
  let call : FrameSuccess.Call q.dst q.cap (initial q h) (resumed q.dst sp ret after) :=
    { orig := physical q.dst (initial q h), final := after, result := ret,
      stack := sp-32, stackSize := 32, unseen := initial q h, loan := ready,
      entered := by simpa only [visible,CrcCopy.outside,Int.sub_add_cancel] using entered q.dst (initial q h) sp,
      returned := by simp only [resumed,CrcCopy.outside,Int.sub_add_cancel]; rfl }
  intro _
  refine ⟨call,?_,?_⟩
  · change (q.dst.toNat:Int)+p+d.length≤sp-32 ∨ sp-32+32≤(q.dst.toNat:Int)+p
    omega
  · change CrcCopyResult.Run _ ((q.dst.toNat:Int)+p) none d.length (sp-32) 32 ret after
    rw [ptr,Int.natCast_add,count,←dlen] at run
    exact run

/-- All observable results of the public start/write/seal sequence. -/
def complete (q : PreparedFrame.Request) (h : Heap) (helper : View → W × View) : Prop :=
  let first := EncoderStart.initialized .v_Compact 1 q.alignment
  let p := EncoderStart.cursor 1 q.alignment
  let r := PreparedFrame.payload q h
  let bits := EncoderText.row first r.ok
  let state := EncoderText.writer first bits r.next.toNat
  let after := if EncoderText.called bits then r.after else h
  let n := PreparedSeal.nextCursor bits p r.next
  let expected := BitVec.ofNat 64 (PreparedFrame.frameSize q h)
  ∃ e, SealDispatch.execute SealDispatch.raw ⟨EncoderSealResult.tag state.f_layout,state.f_failed,
      state.f_compact_length,EncoderSealResult.noField 18446744073709551615⟩ 30 SealDispatch.base {}=some e ∧
    let reply := EncoderSealResult.finish q.dst q.cap 16 n q.alignment (PreparedSeal.address after)
      (PreparedFrame.frameHeap (PreparedFrame.args q h) .v_Compact helper) e
    (reply.present,reply.size)=(if PreparedFrame.admitted q h then (1,expected) else (0,0)) ∧
    PreparedSeal.sourceReturn (PreparedSeal.sealOption reply.present reply.size)=
      (if PreparedFrame.admitted q h then expected else 0) ∧
    (if PreparedFrame.admitted q h then
       (∀ j,reply.heap (q.dst+j)=FrameSuccess.view (PreparedFrame.sourceWire q h)
             (PreparedFrame.relative (PreparedSeal.address h) q.dst) j) ∧
       (∀ addr,q.cap.toNat≤(addr-q.dst).toNat → reply.heap addr=PreparedSeal.address h addr)
     else reply.heap=PreparedSeal.address h)

theorem outcome (q : PreparedFrame.Request) (h : Heap) (sp : Int)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat)
    (schema : PreparedSeal.ready q.dst q.cap q.schema 16) (stack : privateStack q sp)
    (ret : W) (after : Memory)
    (run : PreparedFrame.admitted q h → ∃ a, PreparedCrcCall.captured q h=some a ∧
      CrcCopyResult.Run (physical q.dst (initial q h)) a.x1.toNat none a.x2.toNat (sp-32) 32 ret after) :
    complete q h (resumed q.dst sp ret after) := by
  apply PreparedFrame.outcome q h _ mapped separate schema
  intro yes
  obtain ⟨a,site,executed⟩ := run yes
  exact fromReturn q h sp mapped.1 schema yes stack a site ret after executed

end Norito.Release.PreparedCrcReturn
