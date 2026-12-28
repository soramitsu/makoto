"""Prove termination of every cycle in the linked PMULL CRC64 helper and its public slice entry."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import crc64_machine
import crc64_edges
from core_binding import encoded, run_checker
from release.acyclic_progress import compile_module
from crc16 import inputs, zext
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.checksum_domains import lean


def ranks(raw):
    facts = json.loads(run_checker("release/crc_rank", ["scan"], [raw]))
    return {start: tuple(row) for start, *row in facts["loops"]}


def prove(out, raw, pc, changed, left, right, wrapper, legacy):
    """Replay the generated whole-helper proof or each block plus the composed result."""
    mode = "legacy" if legacy else "chunks"
    layout = "Legacy" if legacy else "RankBase"
    template = ((HERE / "crc64_progress.lean.inc").read_bytes()
                + (HERE / "crc_rank" / (layout + ".lean.inc")).read_bytes())
    cert = json.loads(run_checker("release/crc_rank", [mode], [
        raw, encoded([pc, changed, left, right]), template, "\n".join(wrapper).encode()
    ]))
    if legacy:
        lean(out, "Crc64Progress", cert["base"])
        return cert["base"], None
    compile_module(out, "RankBase", cert["base"], [out])

    def chunk(item):
        start, count, source = item
        name = "RankBlock" + str(start)
        compile_module(out, name, source, [out])
        return dict(first=start, words=count, source_sha256=sha((out / (name + ".lean")).read_bytes()))

    with ThreadPoolExecutor(max_workers=2) as pool:
        evidence = list(pool.map(chunk, cert["blocks"]))
    compile_module(out, "Crc64Progress", cert["source"], [out])
    return cert["source"], dict(base_sha256=sha(cert["base"].encode()), blocks=evidence)


def counterexample(image,address,code,loops,update=False):
    # The original edge and mutant share the complete prefix of this run. Each
    # input byte remains symbolic. The mutated branch itself changes only PC.
    # Prefer a scalar byte-loop backedge when one exists. An unrolled short
    # path supplies an equally observable Z flag at its fixed length tests.
    counters = {end for end, _, _, _, kind in loops.values() if kind == ".one"}
    table = crc64_edges.Table(image)
    for match_counter in (True, False):
        for size in (10, 8, 2, 7):
            seed=inputs(0,64) if update else zext(crc64_edges.MASK,64)
            cpu=crc64_edges.CPU(image,table,address,code,seed,inputs(64,8*size),size,False,update)
            steps=0
            while cpu.pc is not None:
                pc=cpu.pc
                conditional = code[pc] & 0xff00001e == 0x54000000
                if conditional and (not match_counter or pc in counters) and cpu.condition(1):
                    require(cpu.stack == 2, "short CRC path lost its saved frame")
                    flags = cpu.flags
                    changed=code.copy()
                    changed[pc] = 0x54000001  # B.NE to its own PC
                    cpu.words = changed
                    cpu.step()
                    require(cpu.pc == pc and cpu.flags == flags, "mutated edge failed to loop")
                    return pc,changed[pc],steps,size,flags
                require(steps<256, "unexpected short-copy trace")
                cpu.step()
                steps+=1
    raise ValueError("no reached comparison with a nonzero result in short CRC path")



def wrapper_proof(start,wrapper,addr):
    return [
        f"private def wrapper : Array Nat := #{words(wrapper)}",
        f"theorem wrapperShape : Norito.Native.ReleaseCrc.decode wrapper {start} = some {addr} := by decide +kernel",
        "theorem checksumReturns (base lo hi size : Nat) (ord : lo ≤ hi) (fits : hi ≤ size) :",
        f"    match Norito.Native.ReleaseCrc.exec wrapper {start} base lo hi size with",
        "    | some (.returned _) => True",
        f"    | some (.tail dest dst src n) => dest = {addr} ∧ dst = 0 ∧ src = base+lo ∧ n = hi-lo ∧ Returns raw rows 0",
        "    | none => False := by",
        "  rw [Norito.Native.ReleaseCrc.validSpan wrapperShape ord fits]; by_cases h : lo = hi <;> simp [h,helperReturns]",
    ]


def run(imagefile,corefile,out,previous=None):
    image=Image(imagefile)
    timed=corefile is None
    symbol="_mk_crc64_update" if timed else "_mk_crc64_xz_copy"
    machine=crc64_machine.check(imagefile,symbol,False)
    addr,raw=image.symbol(symbol)
    code=words(raw)
    loops=ranks(raw)
    pc,changed,steps,size,(left,right)=counterexample(image,addr,code,loops,timed)
    wrapper=[]
    if timed:
        identity=dict(abi="arbitrary 64-bit incoming CRC, stable source and optional disjoint destination", helper_sha256=sha(raw))
    else:
        core=json.loads(corefile.read_bytes())
        fn,= [i for i,f in enumerate(core["fns"]) if f["name"]=={"module":"frame","name":"crc64_xz"}]
        start,caller_code=image.core_entries(core)[fn]
        wrapper=wrapper_proof(start,caller_code,addr)
        identity=dict(core_sha256=sha(corefile.read_bytes()),entry="frame::crc64_xz",entry_address=start)
    require(machine["whole_routine_words"]==len(code),"unverified CRC64 instruction effects")
    out=out.resolve()
    lean(out,"Flow",(HERE.parent/"Flow.lean").read_text())
    lean(out,"CrcSpan",(HERE/"CrcSpan.lean").read_text())
    archived = json.loads(previous.read_bytes()) if previous is not None else None
    source, chunk_evidence = prove(out, raw, pc, changed, left, right, wrapper,
                                   archived is not None and "rank_chunks" not in archived)
    result=dict(image_sha256=sha(image.data),obligation_sha256=sha(source.encode()),
                helper=symbol,address=addr,words=len(code),
                loop_sites=[dict(start=addr+4*i,backedge=addr+4*end,kind=kind) for i,(end,_,_,_,kind) in loops.items()],
                mutation=dict(pc=addr+4*pc,witness_length=size,copy=False,steps_to_self_edge=steps,new_word=changed),
                domain=machine["domain"])
    result.update(identity)
    if chunk_evidence is not None:
        result["rank_chunks"] = chunk_evidence
    if previous is not None:
        if chunk_evidence is not None:
            require(sha((previous.parent/"RankBase.lean").read_bytes()) == chunk_evidence["base_sha256"],
                    "stale CRC64 rank model")
            for block in chunk_evidence["blocks"]:
                name = f"RankBlock{block['first']}.lean"
                require(sha((previous.parent/name).read_bytes()) == block["source_sha256"], "stale CRC64 rank block")
        require(json.loads(previous.read_bytes())==result and sha((previous.parent/"Crc64Progress.lean").read_bytes())==result["obligation_sha256"],
                "stale CRC64 progress replay")
    write_json(out/"progress.json",result)
    return result


TEMPLATES = HERE / 'crc_bindings'


def prefix_progress(image, core, out, previous=None):
    import crc16

    counts = crc16.run(image, core, release=True)
    entries = image.core_entries(core)
    named = {f['name']['name']: entries[i] for i, f in enumerate(core['fns'])
             if f['name']['module'] == 'literal'}
    addr, code = named['prefix_crc']
    location, wrapper = named['checksum']
    template = (HERE/'crc16_progress.lean.inc').read_bytes() + (TEMPLATES/'prefix.lean.inc').read_bytes()
    result = run_checker('release/crc_bindings', ['prefix'], [
        code, encoded([addr, location, counts['prefix_crc']]), template, wrapper
    ])
    record, source = result.split(b'\n', 1)
    report = json.loads(record)
    require(sha(source) == report['obligation_sha256'], 'CRC16 proof digest differs from generated source')
    lean(out.resolve(), 'Crc16Progress', source.decode())
    report.update(image_sha256=sha(image.data), core_identity=sha(json.dumps(core, sort_keys=True).encode()))
    if previous is not None:
        require(json.loads(previous.read_bytes()) == report and
                sha((previous.parent/'Crc16Progress.lean').read_bytes()) == report['obligation_sha256'],
                'stale CRC16 progress evidence')
    write_json(out/'progress.json', report)
    return report


def check_span(image, core, helper, out):
    index = next(i for i, fn in enumerate(core['fns'])
                 if fn['name'] == {'module': 'frame', 'name': 'crc64_xz'})
    spec = next(i for i, fn in enumerate(core['spec_fns'])
                if fn['name'] == {'module': 'frame', 'name': 'checksum'})
    start, code = image.core_entries(core)[index]
    dest, machine = image.symbol('_mk_crc64_xz_copy')
    facts = dict(fn=core['fns'][index], spec=spec, helper=helper, start=start, dest=dest, size=len(machine))
    generated = run_checker('release/crc_bindings', ['span'], [
        code, encoded(facts), (TEMPLATES/'span.lean.inc').read_bytes(), image.data
    ])
    record, source = generated.split(b'\n', 1)
    out = out.resolve()
    out.mkdir()
    lean(out, 'CrcSpan', (HERE/'CrcSpan.lean').read_text())
    lean(out, 'Candidate', source.decode())
    return json.loads(record)


if __name__ == '__main__' and sys.argv[1:2] == ['--prefix']:
    parser = argparse.ArgumentParser(prog='crc16_progress.sh', description='Check linked PMULL CRC16 progress.')
    for arg in ('image', 'core', 'out'):
        parser.add_argument('--' + arg, type=Path, required=True)
    parser.add_argument('--replay', type=Path)
    args = parser.parse_args(sys.argv[2:])
    result = prefix_progress(Image(args.image), json.loads(args.core.read_bytes()), args.out, args.replay)
    print('Proved CRC16 returns:', list(result['entries']))
    sys.exit(0)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("image","out"):
        p.add_argument("--"+arg,type=Path,required=True)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--core",type=Path,help="release Core certificate for the public CRC64 span wrapper")
    mode.add_argument("--timed",action="store_true",help="verify the seeded _mk_crc64_update in the timing executable")
    p.add_argument("--replay",type=Path)
    a=p.parse_args()
    print("Proved CRC64 loop and caller progress:",len(run(a.image,a.core,a.out,a.replay)["loop_sites"]))
