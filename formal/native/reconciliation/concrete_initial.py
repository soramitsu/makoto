"""Read initial architectural registers from the authenticated full object."""
from pathlib import Path
import re
import subprocess

from concrete_trace import Schema, name, emit
from execution_dimensions import check, read
import integrated_policy as policy

MODES = [0,1,2,4,5,6,8,9,12,13]


def initial(raw,types,source):
    schema = Schema(types,source)
    preamble = raw.decode().split("    unit result;")[0]
    preamble = preamble.split("    sail_int number[32];")[0]
    body = []
    declared = set(re.findall(r"^struct (\w+) \{",preamble,re.M))
    declared.update(re.findall(r"^enum (\w+) \{",preamble,re.M))
    added = []
    selected = {}
    # The device registers initialize to None(). Check that the C
    # initial image agrees before materializing these two Sail values.
    tag = "zoptionzIEInterruptIDz5zK"
    for k in ("__GIC_Pending","__GIC_Active"):
        check("register "+k+" : option(InterruptID) = None()" in source,"device seed")
    start = types.index("enum kind_"+tag+" {")
    added.extend(["enum zInterruptID { "+", ".join(schema.enums["zInterruptID"])+" };",
                  types[start:types.index("\n};",start)+3],
                  "extern struct "+tag+" z__GIC_Pending, z__GIC_Active;"])
    body.append("if(z__GIC_Pending.kind!=Kind_zNonezIEInterruptIDz5zK || "
                "z__GIC_Active.kind!=Kind_zNonezIEInterruptIDz5zK) _exit(72);")
    for key,typ in sorted(schema.globals.items()):
        if not key.startswith("z") or name(key) not in schema.registers:
            continue
        reg = name(key)
        st = schema.registers[reg].split(" = ")[0]
        if key=="zTSTATE":
            fields = [a.strip().rsplit(" ",1) for a in schema.structs["zTMState"].split(";") if a.strip()]
            lines = [emit("r"+str(len(fields)))]
            for c,k in fields:
                x = key+"."+k
                lines.append(emit(name(k)))
                if c.startswith("zz5vec"):
                    item = schema.show("uint64_t" if k=="zX" else "lbits",x+".data[j]",64)
                    lines.append(f'out("v%zu ",{x}.len); for(size_t j=0;j<{x}.len;j++) {{ {item} }}')
                else:
                    w = schema.width(schema.fields["TMState"][name(k)]) if c=="uint64_t" else None
                    lines.append(schema.show(c,x,w))
            show = "\n".join(lines)
        elif key in ("z_Dclone","zRC"):
            show = 'out("v%zu ",z_Dclone.len); for(size_t j=0;j<z_Dclone.len;j++) { '+schema.show("uint64_t","z_Dclone.data[j]",64)+" }"
            show = show.replace("z_Dclone",key)
        elif typ in ("bool","lbits","sail_int"):
            show = schema.show(typ,key)
        elif typ=="uint64_t":
            if st not in schema.widths and not re.fullmatch(r"bits\(\d+\)",st):
                continue
            show = schema.show(typ,key,schema.width(st))
        elif typ.startswith("struct "):
            tag = typ.split()[1]
            if tag=="zProcState":
                show = "dump_zProcState(zPSTATE);"
            elif schema.structs.get(tag,"").strip()=="lbits zbits;":
                show = emit("r1 bits")+schema.show("lbits",key+".zbits")
            elif schema.structs.get(tag,"").strip()=="uint64_t zbits;" and name(tag) in schema.widths:
                show = emit("r1 bits")+schema.show("uint64_t",key+".zbits",schema.width(name(tag)))
            else:
                continue
            if tag not in declared:
                added.append(f"struct {tag} {{"+schema.structs[tag]+"};")
                declared.add(tag)
        elif typ.startswith("enum "):
            tag = typ.split()[1]
            if tag not in schema.enums:
                continue
            if tag not in declared:
                added.append("enum "+tag+" { "+", ".join(schema.enums[tag])+" };")
                declared.add(tag)
            cases = [f'case {k}: {emit("e"+name(k))} break;' for k in schema.enums[tag]]
            show = "\n".join(["switch("+key+") {",*cases,"default: _exit(62); }"])
        elif key in ("zFeatureImpl","z_Z","z_P","z_ZA"):
            if key=="zFeatureImpl":
                added += ["struct "+typ+" {"+schema.structs[typ]+"};",f"typedef struct {typ} {typ};"]
            # C stores element zero first. The reader reverses the list
            # to put index zero last for descending Sail vectors.
            item = schema.show("bool" if key=="zFeatureImpl" else "lbits",key+".data[j]")
            show = f'out("v%zu ",{key}.len); for(size_t j=0;j<{key}.len;j++) {{ {item} }}'
        else:
            continue
        added.append(f"extern {typ} {key};")
        selected[reg] = st
        body += [emit("reg "+reg),show]
    check(len(selected)>1200,"initial bank")
    return ("\n".join([preamble,*added,*body,'out(".\\n");',"}",
        'int main(void) { stream=stdout; model_init();',
        'if(z__InitSystem(UNIT)!=UNIT || have_exception) return 11;',
        "int status; pid_t child;",
        *[f'if((child=fork())<0) return 12; if(!child) {{ out("{i} "); run_case({i},0,NULL); _exit(fflush(stream)!=0); }} if(waitpid(child,&status,0)!=child || status!=0) return 13;' for i in MODES],
        'model_fini(); return fflush(stream)!=0; }'])).encode(),selected


def capture(work,a,model,runtime,driver):
    obj = policy.verify_folder(a.build,model,runtime)
    exe = policy.build.link(work,a.gmp,driver,obj,runtime,policy=True)
    run = subprocess.run([exe],capture_output=True,check=True,timeout=30)
    check(not run.stderr,"unexpected initial state diagnostics")
    return run.stdout



def requests(plain,inputs):
    """Reconstruct direct ABI and expected outputs without consulting the helper log."""
    import struct
    result = []
    modes = [r[1] for r in struct.iter_unpack("<35q",inputs)]
    for i,(mode,line) in enumerate(zip(modes[::2],plain.decode().splitlines()[::2],strict=True)):
        entry,after = line.split(" end ")
        root,bank = after.split(" bank ")
        # Entries are scalars, bit vectors or enums in this ABI.
        _,_,name_,argc,*args = entry.split()
        check(args[int(argc)] in ("reg","."),"unsupported input")
        fields = [i,mode,name_,argc,*args[:int(argc)],root]
        words = iter(bank.split())
        branch,pc,sp = next(words),next(words),next(words)
        check(branch in ("0","1"),"branch flag")
        fields += ["reg __BranchTaken","t" if branch=="1" else "f"]
        for key,v in [("_PC",pc),("SP_EL0",sp)]+[(f"R{j}",next(words)) for j in range(31)]:
            fields.extend(["reg",key,"b64:"+format(int(v),"x")])
        for key,n in [("PSTATE",32),("FPSR",1)]:
            check(next(words)=="r"+str(n),"record")
            fields += ["reg",key,"r"+str(n),*[next(words) for _ in range(2*n)]]
        for key,n in [("_Z",32),("_P",16),("_ZA",256)]:
            check(next(words)==str(n),"vector length")
            fields += ["reg",key,"v"+str(n),*["b"+next(words) for _ in range(n)]]
        fields += ["reg _ZT0","b"+next(words),"."]
        check(list(words)==["status","0"],"extra fields")
        result.append(" ".join(map(str,fields)))
    return ("\n".join(result)+"\n").encode()



def suite(plain,inputs):
    data = requests(plain,inputs)
    row = data.split(b"\n",1)[0].split(b" ",1)[1]
    bad = [
        (b"R0 b64:1000",b"R0 b64:1001"),
        (b"b2048:e101221 ",b"b2048:e101220 "),
        (b" -1 . reg ",b" 1 . reg "),
        (b"i32 i2 i1 ",b"i32 i2 i2 "),
        (b"_PC b64:1000",b"_PC b64:1004"),
        (b"reg FPSR r1 bits b64:0",b"reg FPSR r1 bits b64:1"),
    ]
    for index,(old,new) in enumerate(bad,4180):
        check(row.count(old)==1,"bank control")
        data += str(index).encode()+b" "+row.replace(old,new)+b"\n"
    return data

