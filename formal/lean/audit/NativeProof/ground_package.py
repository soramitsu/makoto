"""Compare closed Norito claims from the actual emitter and ground evaluator."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from frame_checksum import FORMAL, HERE, REPO
from ground_crc import generate


def adapter(work):
    output=subprocess.check_output(["cargo","build","--locked","--offline","-p","kamotsu","--lib","--message-format=json"],
                                   cwd=REPO,text=True)
    libs={a["target"]["name"]:Path(f) for a in map(json.loads,output.splitlines())
          if a["reason"]=="compiler-artifact" for f in a["filenames"] if f.endswith(".rlib")}
    exe=work/"observer"
    subprocess.run(["rustc","--edition=2021","-Dwarnings",str(HERE/"ground_package.rs"),"--extern","ukehi="+str(libs["ukehi"]),
                    "--extern","kamotsu="+str(libs["kamotsu"]),"-L","dependency="+str(libs["makoto_base"].parent),"-o",exe],check=True)
    return exe


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--package",type=Path,required=True)
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-ground-package-") as tmp:
        work=Path(tmp)
        (work/"MakotoPkg").mkdir()
        defs=work/"MakotoPkg/Defs.lean"
        claims=work/"Ground.lean"
        subprocess.run([adapter(work),args.package.resolve(strict=True),defs,claims],check=True)
        terms=claims.read_text()
        header=(HERE/"GroundPackage.lean.inc").read_text()
        proofs=[
            "decide","decide","decide","exact crc9.symm","rw [crcEmpty]; decide",
            "simp [littleOne,m_payload.sf_word_width,Makoto.Seq.len]",
            "simp [littleZero,m_payload.sf_word_width,Makoto.Seq.len]",
            "simp +decide [m_simdutf8.sf_accepts,m_simdutf8.sf_valid_pair,Makoto.Seq.get,utfPair]",
            "simp +decide [m_simdutf8.sf_valid_pair,Makoto.Seq.get]",
        ]
        if terms.count("  ground_check")!=len(proofs):
            raise ValueError("ground observation set changed")
        for proof in proofs:
            terms=terms.replace("  ground_check","  "+proof,1)
        footer="""
end NativeProof.GeneratedGround

open Lean in
run_cmd
  for i in [:9] do
    let n := Lean.Name.str `NativeProof.GeneratedGround ("case" ++ toString i)
    for a in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Disallowed assumption {a} in {n}"
"""
        claims.write_text(header+"\n"+generate()+terms+footer)
        env={**os.environ,"LEAN_PATH":os.pathsep.join([str(work),str(FORMAL/".lake/build/lib/lean")])}
        lean,checker=[subprocess.check_output(["lake","env","which",name],cwd=FORMAL,text=True).strip()
                      for name in ["lean","leanchecker"]]
        for cmd in [[lean,"-Dlinter.unusedVariables=false","-o","MakotoPkg/Defs.olean","MakotoPkg/Defs.lean"],
                    [lean,"-DwarningAsError=true","-o","Ground.olean","Ground.lean"],[checker,"Ground"]]:
            subprocess.run(cmd,check=True,cwd=work,env=env)
        actual=claims.read_text()
        known="theorem case3 : (10673 : Int)"
        if actual.count(known)!=1:
            raise ValueError("missing standard CRC source example")
        claims.write_text(actual.replace(known,"theorem case3 : (10672 : Int)"))
        failed=subprocess.run([lean,"-DwarningAsError=true","Ground.lean"],cwd=work,env=env,
                              text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        line=actual[:actual.index(known)].count("\n")+2
        if failed.returncode==0 or f"Ground.lean:{line}:" not in failed.stdout:
            raise ValueError("changed CRC result did not fail at its proof: "+failed.stdout)
        print(f"{args.package}: {len(proofs)} original claims proved, their negations rejected by Ukehi, "
              "six compact/fixed candidate tests passed, and changed CRC failed independent checking.")


if __name__=="__main__":
    main()
