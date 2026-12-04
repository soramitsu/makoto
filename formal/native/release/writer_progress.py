"""Compose linked writer control flow with returning bulk writes and the full UTF-8 validator."""
import argparse
from functools import cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, words
from macho import Image, require
from norito import sha,write_json
from release.acyclic_progress import UTF_CAP,compile_module,get_report
from release.control_bounds import successors,table_source

BULK = {'payload::put_span','text::write'}
UTF = 'simdutf8::valid_utf8'
PUBLIC = {f'{ns}::write_{kind}' for ns in ('encoder','payload')
          for kind in ('field','bytes','option','result','string')} | {'encoder::write_text','payload::put_tagged'}


def extract(image,core,limits, *, callers=PUBLIC, guards=None):
    guards = guards or {}
    routines = {'::'.join(core['fns'][i]['name'][k] for k in ('module','name')):(pc,data)
                for i,(pc,data) in image.core_entries(core).items()}
    require(limits.keys() == BULK and all(limits[n]['pc']==routines[n][0] for n in BULK),'unbound bulk callee budget')
    callees = {routines[n][0]:(n,limits[n]['instruction_bound_including_ret']) for n in BULK}
    callees[routines[UTF][0]] = (UTF,UTF_CAP)
    imports, probes = linkage(image)
    starts = set(image.starts)
    rows,sites,entries = [],[],[]
    for name in sorted(callers):
        start,data = routines[name]
        ws = words(data)
        active = set()
        costs = {}
        @cache
        def rank(pc):
            require(start<=pc<start+len(data) and (pc-start)%4==0 and pc not in active,'unknown/cyclic writer control')
            active.add(pc)
            w = ws[(pc-start)//4]
            if pc in guards:
                require(w & 0xff00001f == 0x54000001, "expected stack check B.NE")
                w = 0x14000001
            op,kids=successors(pc,w,imports,probes,starts,None)
            if op=='call' or (w>>26==5 and not start<=kids[0]<start+len(data)):
                q=kids[0]
                require(q in callees,'writer handoff has no callee bound')
                callee,n=callees[q]
                sites.append(dict(pc=pc,target=q,callee=callee,caller=name,kind='BL' if op=='call' else 'B',callee_cap=n))
                tail=rank(kids[1]) if op=='call' else 0
                total=1+n+tail
            else:
                require(op!='stop' and pc not in probes and (w>>26!=37),'unexpected Darwin import in writer')
                total=1+max((rank(q) for q in kids),default=0)
            active.remove(pc)
            costs[pc]=total
            return total
        entries.append(dict(name=name,start=start,instruction_budget=rank(start)))
        rows.extend((p,0x14000001 if p in guards else ws[(p-start)//4],n,start,start+len(data)) for p,n in costs.items())
    require(len({x['pc'] for x in sites})==len(sites), 'duplicate writer handoff')
    if callers == PUBLIC:
        require(len(sites)==14, 'unexpected public writer handoff inventory')
    return entries,sorted(rows),sorted(sites,key=lambda x:x['pc']),routines[UTF][0]


def image_module(entries,rows,sites,utf_pc, *, namespace="WriterProgress", extra=""):
    legal=sorted({v['start'] for v in entries} | {v['target'] for v in sites})
    first=next(s for s in sites if s['callee']=='payload::put_span')
    dest=next(s['target'] for s in sites if s['target']!=first['target'])
    branch=0x94000000|(((dest-first['pc'])//4)%2**26)
    return '\n'.join(['import Acyclic',f'namespace Norito.Release.{namespace}',
        'open Norito.Release.Bounds Norito.Release.Acyclic Norito.Native.Flow',
        'set_option maxRecDepth 65536','set_option maxHeartbeats 0',
        f'def imageEnv : Env := ⟨#{legal},#[],#[],#[]⟩',f'def imageTable : Table := {table_source(rows)}',
        'def entries : List (Nat × Nat) := ['+','.join(f"({v['start']},{v['instruction_budget']})" for v in entries)+']',
        'def sites : List (Nat × Nat × Nat) := ['+','.join(f"({v['pc']},{v['target']},{v['callee_cap']})" for v in sites)+']',
        'def lookupLimit (p d : Nat) := (sites.find? (fun (k,q,_) => k == p && q == d)).map (fun row => row.2.2)',
        'def linked := fun p => decodeOp imageEnv lookupLimit p (lookup imageTable p)',
        f'def utf := {utf_pc}',f'def utfCap := {UTF_CAP}',
        'theorem ranked : certificate imageEnv lookupLimit imageTable = true := by decide +kernel',
        'theorem costs : entries.all (fun (p,n) => 0 < n && creditAt imageTable p == n) = true := by decide +kernel',
        f'def mutatedWord := {{(lookup imageTable {first["pc"]}) with code := {branch:#x}}}',
        f'theorem wrongBulkTarget : ((decodeOp imageEnv lookupLimit {first["pc"]} mutatedWord).map '
        f'(Acyclic.fits (creditAt imageTable) (creditAt imageTable {first["pc"]}))).getD false = false := by decide +kernel',
        extra,f'end Norito.Release.{namespace}',''])


def run(image,core,out,*,bulk,utf8,vector,scalar,control,acyclic):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    bulk,utf8,vector,scalar,control,acyclic=[Path(p).resolve() for p in (bulk,utf8,vector,scalar,control,acyclic)]
    digest=sha(image.data)
    limits=get_report(bulk,'bulk-progress.json',digest)['entries']
    get_report(utf8,'utf8-complete.json',digest)
    get_report(acyclic,'acyclic-progress.json',digest)
    entries,rows,sites,utf_pc=extract(image,core,limits)
    paths=[out,bulk,utf8,vector,scalar,control,acyclic]
    image_sha=compile_module(out,'WriterImage',image_module(entries,rows,sites,utf_pc),paths)
    kernel_sha=compile_module(out,'WriterComplete',(HERE/'writer_progress.lean.inc').read_text(),paths)
    report={'image_sha256':digest,'entries':entries,'handoffs':sites,'concrete_caller_words':len(rows),
            'image_module_sha256':image_sha,'source_sha256':kernel_sha,
            'theorem':'Norito.Release.WriterProgress.allWritersReturn',
            'domain':'ordinary ARM64 and returning Darwin ABI on admitted caller and private memory; all register values and branch outcomes within the bulk progress contract',
            'units':'linked instructions including callees and RET; bulk callee costs charge their certified upper bounds, while Darwin internals are outside the count'}
    write_json(out/'writer-progress.json',report)
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out','bulk','utf8','vector','scalar','control','acyclic'):
        parser.add_argument('--'+key,type=Path,required=True)
    a=parser.parse_args()
    r=run(Image(a.image),json.loads(a.core.read_bytes()),a.out,**{k:getattr(a,k) for k in ('bulk','utf8','vector','scalar','control','acyclic')})
    print(len(r['entries']),'complete writer entry bounds')
