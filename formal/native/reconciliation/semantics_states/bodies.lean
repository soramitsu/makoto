import SemanticsBodies
open NiuePay.SemanticsMachine NiuePay.SemanticsImage NiuePay.SemanticsBodies
def layout : Layout := sample
def names := [Cfinv,Axflag,Xaflag,Setpan,Sevl]
def decoders := ["zdecode_aarch32_instrs_SEVL_A1enc_A_txt","zdecode_aarch32_instrs_SEVL_T1enc_A_txt",
  "zdecode_aarch32_instrs_SEVL_T2enc_A_txt"]
def words (s : String) : List Word := (s.splitOn " ").map (fun x => BitVec.ofNat 64 x.toNat!)
def step (s : String) : String :=
  match words s with
  | f::x::xs =>
    let h := putWords (fun _ => some 0) ((List.range 9).zipWith (fun i x => (layout.place i,x)) xs)
    match invoke (bytes layout) (program (fun _ => 4096)) 40 5 ((names ++ decoders).getD f.toNat "") [x] ⟨h,[],0⟩ with
    | .ok (v,s) => " ".intercalate ((v::(List.range 9).map (fun i => read s.heap (layout.place i) 8)).map
        (fun w => toString w.toNat))
    | .error .aborted => "aborted"
    | .error e => reprStr e
  | _ => "empty"
partial def loop (i o : IO.FS.Stream) : IO Unit := do
  let s ← i.getLine
  if s.isEmpty then return
  o.putStrLn (step s.trimAscii.toString)
  loop i o
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
