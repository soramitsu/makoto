"""Generate a harness for every register declared in the policy object."""
from collections import Counter
import json
from pathlib import Path
import re
import struct
import subprocess

import concrete_replay as replay
import concrete_supplement as supplement
from concrete_replay import trace, check, read, policy, initial, digest, abi

HERE = Path(__file__).resolve().parent


def registers(schema, preamble, base, already):
    declared = set(re.findall(r"^struct (\w+) \{",preamble+base,re.M))
    output = []
    added = []
    for key in sorted(set(schema.registers)-already.keys()):
        if key.startswith("__GIC_"):
            # The original initial bank printer checks both tags are None.
            output.append(trace.emit("reg "+key+" o"))
            continue
        if key=="__emulator_termination_opcode":
            check(schema.registers[key]=="option(bits(32)) = None()","opcode type")
            output.append("extern struct zoptionzIbzK z__emulator_termination_opcode;\n"
                          "if(z__emulator_termination_opcode.kind!=Kind_zNonezIbzK) _exit(73);")
            output.append(trace.emit("reg "+key+" o"))
            continue
        k = "z"+key
        tag = schema.globals[k]
        source = schema.registers[key].split(" = ")[0]
        m = re.fullmatch(r"vector\((\d+), (\S+)\)",source)
        check(m,"nonvector register "+key)
        n,ty = m.groups()
        storage = re.fullmatch(r"\s*size_t len;\s*([\w ]+) \*data;\s*",schema.structs[tag])
        check(storage,"unknown storage "+tag)
        item = storage[1]
        x = k+".data[j]"
        if item.startswith("struct "):
            name = item.split()[1]
            check(trace.name(name)==ty and schema.structs[name].strip()=="uint64_t zbits;",
                  "unknown vector record")
            if name not in declared:
                added.append(f"struct {name} {{"+schema.structs[name]+"};")
                declared.add(name)
            show = trace.emit("r1 bits")+schema.show("uint64_t",x+".zbits",schema.width(ty))
        elif item=="uint64_t":
            show = schema.show(item,x,schema.width(ty))
        else:
            check((item,ty) in (("sail_int","int"),("bool","bool")),"unknown vector item")
            show = schema.show(item,x)
        if tag not in declared:
            added.extend([f"struct {tag} {{"+schema.structs[tag]+"};",f"typedef struct {tag} {tag};"])
            declared.add(tag)
        added.append(f"extern {tag} {k};")
        output.append(f"if({k}.len!={n} || !{k}.data) _exit(74);")
        output.append(trace.emit("reg "+key+" v"+n)+f"for(size_t j=0;j<{n};j++) {{ {show} }}")
    return "\n".join([base,*added,*output,'out(".\\n");'])


def harness(model,source,programs,sigs):
    symbols = sorted(sigs)
    index = abi.census.index(model)
    bodies = {k:model[index[k]].decode() for k in symbols}
    types = model[:model.index(b"unit zexecute_")].decode()
    schema = trace.Schema(types,source)
    actual = re.findall(rb"^// register (\w+)\n(?:\w+ )+(z\w+);$",model,re.M)
    check(len(actual)==len(schema.registers)==1391 and
          {a.decode() for a,b in actual}==set(schema.registers) and
          all(a.decode()==trace.name(b.decode()) for a,b in actual),"C register census")
    check(set(re.findall(r"^register\s+(\w+)",source,re.M))-schema.registers.keys()==
          {"__isla_vector_gpr"},"unexpected source-only register")
    raw = trace.direct(schema,programs,sigs,bodies,types)
    seed,selected = initial.initial(raw,types,source)
    before,body = seed.decode().split("static void run_case(",1)
    init,tail = body.split("{\n",1)[1].split("enum zInterruptID {",1)
    base = "enum zInterruptID {"+tail.split('out(".\\n");',1)[0]
    tag = types.index("enum kind_zoptionzIbzK {")
    before += types[tag:types.index("\n};",tag)+3]+"\n"
    dump = registers(schema,before,base,selected)
    run = "sail_int number[32];"+raw.decode().split("    sail_int number[32];")[1].split(
        "    if(!have_exception && result!=UNIT)")[0]
    check(run.count(" observe();")==len(symbols),"dispatch table")
    code = (HERE/"closure_run.c").read_text()
    for label,value in [("execute",run.replace(" observe();","")),("initialize",init),("registers",dump)]:
        marker = "/* "+label+" */"
        check(code.count(marker)==1,label)
        code = code.replace(marker,value)
    return (before+code).encode(),list(selected)+sorted(schema.registers.keys()-selected.keys())


def generate(a):
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    programs = json.loads(read(a.effects/"values/targets.json",64<<20,replay.PROGRAMS))
    sigs = json.loads(read(a.arm/"compiler/execution-formals/signatures.json",32<<20,replay.FORMALS))
    check(len(sigs)==2573,"signature count")
    programs = {k:programs.get(k,[]) for k in sorted(sigs)}
    driver,keys = harness(model,policy.source(a.packet)[1],programs,sigs)
    return model,runtime,driver,keys,programs,sigs


def prior(a,folder,name):
    pin = replay.REPORT if folder=="replay" else supplement.PIN
    root = a.concrete/folder
    report = json.loads(read(root/"report.json",1<<20,pin))
    return read(root/name,64<<20,report["files"][name])


def events(line):
    fields = line.split()
    check(len(fields)==2+3*int(fields[1]),"wrong event count")
    return [(k,int(a),int(v)) for k,a,v in zip(fields[2::3],fields[3::3],fields[4::3],strict=True)]


def prepare(a,programs,sigs):
    indices = {k:i for i,k in enumerate(programs)}
    symbols = {trace.name(k):k for k in programs}
    # The archived target numbers are local to each family. Retrieve the first
    # probe of the primary bank by the global program index.
    record = struct.Struct("<35q")
    direct = replay.requests_for("supplement",programs,sigs,programs)
    full = []
    traffic = []
    for folder in ("replay","supplement"):
        log = prior(a,folder,"direct.log").decode().splitlines()[::2]
        inputs = list(record.iter_unpack(prior(a,folder,"cases.bin")))[::2]
        for row,item in zip(log,inputs,strict=True):
            name = row.split(" ",3)[2]
            key = symbols[name]
            _,mode,_,*args = item
            orig = record.unpack_from(direct,2*record.size*indices[key])
            check(orig[1] == mode&~4 and tuple(args)==orig[3:],"case changed")
            full.append((mode,(indices[key],*args),row.split(" ",2)[2].split(" . end ")[0].split(" reg ")[0]))
        traffic += list(map(events,prior(a,folder,"c-memory.txt").decode().splitlines()))
    check(len(full)==len(traffic)==5146 and Counter(v[1][0] for v in full)==
          Counter({k:2 for k in range(2573)}),"target coverage")
    # Seed every address used on the original zero-backed runs. Use a byte
    # determined only by the address and guaranteed to differ from zero.
    def pattern(addr):
        return (addr*139+addr//257+31)%255+1
    image = {p:pattern(p) for p in sorted({p for row in traffic for _,p,_ in row})}
    writers = [(i,{p:v for op,p,v in row}) for i,row in enumerate(traffic)
               if row and all(op=="W" for op,p,v in row)]
    schedule = [(i,) for i in range(len(full))]
    for j,row in enumerate(traffic):
        needed = {p for op,p,_ in row if op=="R"}
        if not needed:
            continue
        # Match a predecessor on address overlap without switching the
        # initial register mode between the two invocations.
        choices = [(len(needed & w.keys()),sum(image[p]!=w[p] for p in needed & w.keys()),i)
                   for i,w in writers if full[i][0]==full[j][0] and needed & w.keys()]
        if choices:
            schedule.append((max(choices)[-1],j))
    return full,traffic,image,schedule


def encode(full,image,schedule):
    out = [struct.pack("<Q",len(image)),*(struct.pack("<QQ",p,v) for p,v in image.items())]
    for mode in initial.MODES:
        out.append(struct.pack("<68q",mode,*([0]*67)))
    for chain in schedule:
        row = [full[chain[0]][0],len(chain)]
        for i in chain:
            check(full[i][0]==row[0],"mixed mode")
            row.extend(full[i][1])
        out.append(struct.pack("<68q",*row,*([0]*(68-len(row)))))
    return b"".join(out)


def instrument(rts):
    # Only publish accesses made after the initial memory image is loaded.
    wrapped = replay.ram_instrument(rts)
    hook = b"""extern int observation;
static void record_byte(char op, uint64_t address, uint64_t value) {
    if(observation<0) return;
    if(value>255 || dprintf(STDOUT_FILENO,"%d %c %llu %llu\\n",observation,op,
       (unsigned long long)address,(unsigned long long)value)<0) _exit(91);
}
"""
    return wrapped[:wrapped.index(b"static void record_byte(")]+hook+wrapped[wrapped.index(
        b"\nvoid write_mem(",wrapped.index(b"static void record_byte(")):]


def observed(work,gmp,runtime,inputs,plain):
    (work/"rts.c").write_bytes(instrument(runtime["rts.c"]))
    subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                    "-I",gmp.resolve()/"include","trial.c",*policy.build.SOURCES,"armv9.o",
                    "-L",gmp.resolve()/"lib","-lgmp","-lz","-o","observed"],cwd=work,check=True)
    run = subprocess.run(["./observed","observed.txt"],cwd=work,input=inputs,capture_output=True,
                         timeout=900,check=True)
    check(not run.stderr and read(work/"observed.txt",512<<20)==plain,"observer changed bank")
    return run.stdout


def native(work,a,model,runtime,driver,inputs):
    obj = policy.verify_folder(a.build,model,runtime)
    exe = policy.build.link(work,a.gmp,driver,obj,runtime,policy=True)
    run = subprocess.run([exe,"plain"],cwd=work,input=inputs,capture_output=True,timeout=900,check=True)
    check(not run.stderr and not run.stdout,"C diagnostics")
    plain = read(work/"plain",512<<20)
    return plain,observed(work,a.gmp,runtime,inputs,plain)


def plugin():
    code = replay.plugin().decode()
    def replace(text,old,new):
        check(text.count(old)==1,"Sail plugin boundary "+old)
        return text.replace(old,new)

    code = replace(code,"  | 'u' -> V_unit","  | 'o' -> V_ctor (\"None\",[V_unit])\n  | 'u' -> V_unit")
    code = code[:code.index("    let seed = List.fold_left")]+code[code.index("    Hashtbl.add seeds"):]
    pre = (HERE/"closure_state.ml").read_text()
    code = replace(code,"let access op args =",pre+"\nlet access op args =")
    code = replace(code,"~default:Big_int.zero in",
                   "~default:(Option.value (Hashtbl.find_opt image (at i)) ~default:Big_int.zero) in")
    begin = code.index("  Hashtbl.clear memory;",code.index("let run_bank"))
    code = code[:begin]+"  let mode,phase,seed = start () in\n"+code[code.index("  let name = take ()",begin):]
    code = code[:code.index("  position:=\"outcome\";",code.index("let run_bank"))]+(
        "  complete mode phase seed result\n\n")+code[code.index("let execute_bank"):]
    code = replace(code,"  read_seeds ();","  read_seeds (); load_image ();")
    code = replace(code,"  execute_bank state;\n  execute state","  execute_bank state")
    return code.encode()


def snapshot(line,keys):
    check(line.endswith(b" .\n"),"missing line end")
    header,*values = line[:-3].split(b" reg ")
    check(len(values)==len(keys),"incomplete register bank")
    return header,values


def reduce_bank(plain,keys,full,schedule):
    import io
    lines = iter(io.BytesIO(plain))
    seeds,by_mode = [],{}
    for mode in initial.MODES:
        line = next(lines)
        header,values = snapshot(line,keys)
        check(header==str(mode).encode() and
              [v.split(b" ",1)[0].decode() for v in values]==keys,"wrong seed")
        seeds.append(line)
        by_mode[mode] = values
    bank = []
    for chain in schedule:
        for phase,i in enumerate(chain):
            mode,_,entry = full[i]
            header,values = snapshot(next(lines),keys)
            info,tag = header.decode().split(" end ")
            check(info==f"{len(bank)} {mode} {phase} {entry}" and tag in replay.OUTCOMES and
                  (phase+1==len(chain) or tag=="-1"),"C entry "+info+" vs "+entry)
            diff = []
            for base,actual in zip(by_mode[mode],values,strict=True):
                if actual!=base:
                    check(actual.split(b" ",1)[0]==base.split(b" ",1)[0],"reordered register")
                    diff.extend([b" reg ",actual])
            bank.append(header+b"".join(diff)+b" .\n")
    check(next(lines,None) is None,"extra states")
    return b"".join(seeds),b"".join(bank)


def image_bytes(image):
    return "".join(f"{p} {v}\n" for p,v in image.items()).encode()
