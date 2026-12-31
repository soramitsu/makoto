import DataStreamReserve
import DataCertSteps

/-! Canonical Core example with sparse, reordered read destinations.
    The selected response is in the middle of the stream and at the
    start of the locals table. Two unused locals stay empty. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Demo
open Schema Goal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

def location : Span := ⟨0,0,1⟩

def builtin : Func :=
  ⟨⟨"@builtin","read_byte"⟩,true,false,false,false,[],[],byteType,
    [],[],[],none,[],[.Io],none,some .ReadByte,false,⟨4294967295,0,0⟩⟩

def slot (i : Nat) : LocalDecl := ⟨.Temp i,byteType,false,false,location⟩

def call (i j : Nat) : Stmt := ⟨.Call (some j) (.Fn 0) [] [],i,location⟩

def code (slots : List Nat) (k : Nat) : Block :=
  slots.zipIdx.map (fun (j,i) => call i j) ++
    [⟨.Return (some (.Copy k)),slots.length,location⟩]

def reader (locals : Nat) (slots : List Nat) (k : Nat) : Func :=
  ⟨⟨"main","main"⟩,false,false,false,false,[],[],byteType,
    (List.range locals).map slot,[],[],none,[],[.Io],some (code slots k),none,false,location⟩

def program (f : Func) (g : Func := builtin) : Schema.Program :=
  ⟨"reader",["src/main.mkt"],[],[],[],[],[g,f],[],some 1⟩

def bytes (p : Schema.Program) (fuel : Nat := 256) : List UInt8 :=
  match Windows.CoreBytes.encode fuel (Schema.encode p) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

def sparse : Schema.Program := program (reader 5 [2,0,4] 0)
def picked : Plan := ⟨1,[2,0,4],0⟩

theorem decoded : decodeAt 256 (bytes sparse) = some sparse := by evaluate

theorem accepted : verify (bytes sparse) = some (sparse,picked) := by
  have parsed : Subset.readCore (bytes sparse) = some sparse := by
    rw [Subset.readExact]
    exact decodeAll_iff.mpr ⟨256,decoded⟩
  rw [verify,parsed]
  cbv

theorem middle (input : Oracle) :
    ∃ out, streamedEntry (bytes sparse) 1 [] ⟨4,1⟩ 4 input = .success out ∧
      out.value = byteValue (input 1) ∧ out.memory.input = after input 3 ∧
      out.memory.live.store.locals[2]? = some (byteValue (input 0)) ∧
      out.memory.live.store.locals[4]? = some (byteValue (input 2)) := by
  obtain ⟨out,hit,ok⟩ := Series.complete (b := ⟨4,1⟩) (n := 4)
    accepted (by exact ⟨by decide,by decide,by decide⟩) input
  exact ⟨out,hit,ok.value,ok.suffix,ok.slots 2 (by decide),ok.slots 4 (by decide)⟩

#print axioms decoded
#print axioms accepted
#print axioms middle
end Makoto.S1.Raw.Full.Calls.Series.Demo
