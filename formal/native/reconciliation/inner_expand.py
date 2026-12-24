#!/usr/bin/env python3
"""Check all 27 inner AdvSIMD expansion requests and their operand results."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import execution_helpers as helpers
import inner_guarded as guarded
import inner_paths as paths
import inner_requests as requests
import operand_proofs as proof
from open_operands import abi,base,check,dims,read

REPORT = "6e226745797bd210c0aa032b5fa90743dcfc91e2eb8bddd7212ad21d8683ff98"


def inputs(a):
    files,parts = {},[]
    for src,pin in ((a.guarded,guarded.REPORT),(a.requests,requests.REPORT),
                    (a.paths,paths.REPORT),(a.operands/"helpers",helpers.REPORT)):
        _,part = dims.pinned(src,pin)
        parts.append(part)
        for k,v in part.items():
            if k.endswith(".lean"):
                check(files.setdefault(k[:-5],v.decode())==v.decode(),"different "+k)
    _,old = dims.pinned(a.root/"execution-operands",base.REPORT)
    check(old["ExecutionOperands.lean"]==parts[3]["ExecutionOperands.lean"],"other operands")
    return files,parts


def main():
    p = proof.parser(__doc__)
    for n in ("guarded","requests","paths","operands"):
        p.add_argument("--"+n,type=Path,required=True)
    a = p.parse_args()
    check(bool(a.out)==bool(a.lean_bin),"use --lean-bin with --out")
    files,parts = inputs(a)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)/"proof"
        if a.out:
            logs = base.dispatch_audit.replay(files,work,a.lean_bin.resolve(),3)
        else:
            logs = json.loads(read(a.archive/"report.json",1<<20,REPORT))["logs"]
        import inner_expand_rows as rows
        rows.complete(a,files,parts,logs,work,REPORT)


if __name__=="__main__":
    main()
