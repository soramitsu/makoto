"""Drive the two native adapters' actual observer code with synthetic inputs."""
import argparse
from itertools import permutations
from pathlib import Path
from struct import pack
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import regenerated_run as run, regenerated_compare as compare
else:
    import regenerated_run as run
    import regenerated_compare as compare

HERE = Path(__file__).resolve().parent
START = 0x100000000
TABLE = 0x40000000
MASK = 2**64-1
PERMS = tuple(permutations(range(4)))
check = run.check


def words(*xs):
    return pack("<"+"Q"*len(xs), *xs)


def invoke(folder, name, raw, failure=None):
    dest = folder/name
    dest.mkdir()
    result = subprocess.run([folder/"fixture"], cwd=dest, input=raw,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if failure is not None:
        check(result.returncode == 41 and result.stderr == (failure+"\n").encode(),
              "missed refusal "+name+": "+str(result.stderr[:250]))
        return
    check(result.returncode == 0 and not result.stderr, "fixture failed "+str(result.stderr[:200]))
    return {key:(dest/(key+".bin")).read_bytes() for key in ("bank","instructions","branches")}


def command(events, after):
    return words(len(events))+b"".join(words(*x) for x in events)+after


def image(pc, index, bank):
    return words(pc,index%5,index//5%8,*bank)


def descriptor(offset):
    i = offset//8
    value = (i << 30) | 0x741 | (1 << 53) | (128 if i == 4 else 1 << 54)
    return (TABLE+offset, value.to_bytes(8,"little")[offset%8], False)


def valid(folder):
    pc, bank = START, [0]*97
    raw = bytearray(image(pc,0,bank)+words(130))
    initial = words(pc,*bank)
    packets = bytearray()
    branches = bytearray([0])
    all_counts, all_lanes, changed, seen = set(),set(),set(),set()
    seen.add(0)
    total = 0
    for step in range(1,131):
        length, write = divmod(step-1,2)
        all_counts.add((length,write))
        lanes = PERMS[step%24]
        all_lanes.add(lanes)
        fetch = bytes((step+11*k)%256 for k in range(4))
        data = [(0x300000001+(i//2), (i//2+step)%256, write) for i in range(length)]
        events, tags = [], []
        # Interleave every table byte, both directions of data and all
        # 24 fetch permutations. Alternate repeated data at the same address.
        for j in range(96):
            offset = 32+(j+step)%96
            events.append(descriptor(offset))
            tags.append(offset)
            if j < length:
                events.append(data[j])
                tags.append(128+j)
            if j in (0, 11, 51, 95):
                lane = lanes[(0, 11, 51, 95).index(j)]
                events.append((pc+lane, fetch[lane], False))
                tags.append(lane)
        if step == 1:
            filler = 255-len(tags)
            events += [descriptor(32)]*filler
            tags += [32]*filler
        now = bank[:]
        for i in range(step%98):
            now[i] ^= 0xf0000000 if i == 32 else (0xfedcba9876543211+step+i)&MASK
        updates = [(i,v) for i,v in enumerate(now) if bank[i] != v]
        changed.add(len(updates))
        pc += 4
        raw += command(events,image(pc,step,now))
        bank = now
        packets += words(pc)+fetch+bytes([len(tags), length, write if data else 0,len(updates)])
        packets += bytes(tags)
        for addr,byte,_ in data:
            packets += pack("<QB",addr,byte)
        for index,value in updates:
            packets += pack("<BQ",index,value)
        code = step%5 + 8*(step//5%8)
        branches.append(code)
        seen.add(code)
        total += len(events)
    actual = invoke(folder,"positive",raw)
    check(actual == dict(bank=initial, instructions=packets, branches=branches), "different serialized bytes")
    check(len(seen)==40 and len(all_counts)==130 and len(all_lanes)==24 and len(changed)==98,
          "incomplete coverage")
    return dict(steps=130, events=total, branch_forms=len(seen), lengths_by_direction=len(all_counts),
                fetch_orders=len(all_lanes), delta_sizes=len(changed),
                streams={k:[len(v),run.digest(v)] for k,v in actual.items()})


def invalid(folder):
    zeros = [0]*97
    def program(events):
        return image(START,0,zeros)+words(1)+command(events,image(START+4,0,zeros))
    fetch = [(START+i,i,False) for i in range(4)]
    desc = descriptor(32)
    byte = (5,7,True)
    cases = [
        ("missing", fetch[1:], "missing instruction fetch"),
        ("twice", fetch+fetch[:1], "repeated instruction byte"),
        ("write", [(START,1,True)], "repeated instruction byte"),
        ("stale", [(TABLE+32,0xc0,False)], "wrong descriptor byte"),
        ("outside", [(TABLE+128,0,False)], "wrong descriptor byte"),
        ("overwrite", [(TABLE+32,0xc1,True)], "wrong descriptor byte"),
        ("direction", fetch+[byte,(5,7,False)], "unexpected mixed or long data transfer"),
        ("count", [byte]*65, "unexpected mixed or long data transfer"),
        ("events", [desc]*256, "step event bounds"),
        ("large", [(0x10,256,False)], "step event bounds"),
    ]
    for name,events,message in cases:
        invoke(folder,name,program(events),message)
    for k in range(5,11):
        invoke(folder,"kind"+str(k),words(START,k,0,*zeros,0),"unexpected branch kind")
    return [x[0] for x in cases]+["kind"+str(k) for k in range(5,11)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model",type=Path,required=True)
    parser.add_argument("--gmp",type=Path,required=True)
    parser.add_argument("--out",type=Path,required=True)
    args = parser.parse_args()
    check(not args.out.exists() and sys.byteorder == "little","fresh path and little endian required")
    model = run.read(args.model,512 << 20,"missing C")
    check(run.digest(model) in (run.sail.MODEL,run.NEW_MODEL),"unrecognized model")
    first,other = run.adapter(model,True),run.adapter(model,False)
    inputs = {key:first[key] for key in ("step_stream.h","regenerated_run.h","kind.h")}
    check(all(other[key]==value for key,value in inputs.items()),"different observers")
    inputs["callback_fixture.c"] = (HERE/"callback_fixture.c").read_bytes()
    with TemporaryDirectory(prefix="callback-check-") as tmp:
        folder = Path(tmp).resolve()
        for key,raw in inputs.items():
            (folder/key).write_bytes(raw)
        gmp = args.gmp.resolve(strict=True)
        subprocess.run(["clang","-std=c11","-O2","-Wall","-Wextra","-Werror","-I",gmp/"include",
                        "callback_fixture.c","-L",gmp/"lib","-lgmp","-o","fixture"],cwd=folder,check=True)
        report = dict(model=run.digest(model),inputs={k:run.digest(v) for k,v in inputs.items()},
                      accepted=valid(folder),refused=invalid(folder))
    with args.out.open("xb") as f:
        f.write(compare.canonical(report))
    print(report["accepted"],len(report["refused"]),"refusals")


if __name__ == "__main__":
    main()
