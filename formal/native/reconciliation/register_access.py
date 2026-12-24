"""Check the complete set of emitted Arm bitfield readers and updates."""
import argparse
from collections import Counter
from dataclasses import dataclass, asdict
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import barrier_effects as barrier
import register_trials as trials
from top_reader import ControlReader

edges, read, check, digest = barrier.edges, barrier.read, barrier.check, barrier.digest
gen = edges.gen
correspond, encode = edges.census.correspond, edges.formals.encode
HERE = Path(__file__).resolve().parent
SPLIT = "z_update_DBGOSLSR_Type_OSLM"
PIN = "6a625b28a16f6a46d3e51379728f9748ea71b784b95bc50d0dcddab402dd94ed"


@dataclass(frozen=True)
class Field:
    struct: str
    member: str
    width: int
    pieces: tuple


def span(s):
    m = re.fullmatch(r"(\d+)(?:\.\.(\d+))?",s)
    check(m, "unknown range "+s)
    return int(m[1]), int(m[2] or m[1])


def ranges(s):
    if s.startswith("("):
        check(s.endswith(")"),"unbalanced field")
        high, rest = s[1:-1].split(" @ ",1)
        return (span(high),*ranges(rest))
    return (span(s),)


def source(packet):
    root = packet/"inputs/new/arm-v9.4-a"
    inputs = gen.pin.arm(root,"new")[0]["inputs"]
    text = "\n".join(read(root/path,12<<20,pin).decode() for path,pin in inputs)
    types, fields = set(), {}
    for m in re.finditer(r"^bitfield (\w+) : bits\((\d+)\) =\s*\{([^}]+)\}",text,re.M):
        name, width = m[1], int(m[2])
        check(name not in types and width in (32,64,128),"changed Arm type")
        types.add(name)
        for decl in m[3].strip().split(","):
            key, expr = map(str.strip,decl.split(":"))
            code = encode(name+"_"+key)[1:]
            parts = ranges(expr)
            check(code not in fields and all(0 <= lo <= hi < width for hi,lo in parts),
                  "duplicate field or invalid range")
            fields[code] = Field(name,key,width,parts)
    check(len(types) == len(re.findall("^bitfield ",text,re.M)) == 743 and len(fields) == 5836,
          "lost bitfields")
    return fields


def limits(hi, lo, i):
    return f"""RECREATE(sail_int)(&zghz3{i});
       CONVERT_OF(sail_int, mach_int)(&zghz3{i}, INT64_C({hi}));
       RECREATE(sail_int)(&zghz3{i+1});
       CONVERT_OF(sail_int, mach_int)(&zghz3{i+1}, INT64_C({lo}));"""


def bits(v, n, m):
    return f"(safe_rshift(UINT64_MAX,64-{n}) & ({v} >> INT64_C({m})))"


def getter(name, f):
    tag = encode(f.struct)
    hi,lo = f.pieces[0]
    check(len(f.pieces) in (1,2),"unsupported split reader")
    if f.width == 128:
        check(len(f.pieces) == 1,"split wide field")
        body = f"""
          RECREATE(lbits)(&zghz31); COPY(lbits)(&zghz31,zv.zbits);
          {{ {limits(hi,lo,2)}
             RECREATE(lbits)(&zghz34);
             vector_subrange_lbits(&zghz34,zghz31,zghz32,zghz33);
             zcbz31=CONVERT_OF(fbits,lbits)(zghz34,true); }}"""
    elif len(f.pieces) == 1:
        body = "uint64_t zgaz31; zgaz31=zv.zbits; zcbz31="+bits("zgaz31",hi-lo+1,lo)+";"
    else:
        body = ""
        for j,(h,l) in enumerate(f.pieces):
            v = f"zgaz3{j+1}"
            body += f"""uint64_t zgaz3{j+3}; {{
                uint64_t {v}; {v}=zv.zbits; zgaz3{j+3}={bits(v,h-l+1,l)}; }}"""
        bottom, base = f.pieces[1]
        body += f"zcbz31=(zgaz33 << {bottom-base+1}) | zgaz34;"
    return f"""uint64_t {name}(struct {tag} zv) {{
        __label__ end_function_1,end_block_exception_2;
        uint64_t zcbz31; {body}
        end_function_1:; return zcbz31;
        end_block_exception_2:; return UINT64_C(0xdeadc0de); }}"""


def store(width, piece, i, arg, data, dst):
    h,l = piece
    return f"""{{
      RECREATE(lbits)(&zghz3{i});
      CONVERT_OF(lbits,fbits)(&zghz3{i},{data},UINT64_C({width}),true);
      {limits(h,l,i+1)}
      RECREATE(lbits)(&zghz3{i+3});
      CONVERT_OF(lbits,fbits)(&zghz3{i+3},{arg},UINT64_C({h-l+1}),true);
      RECREATE(lbits)(&zghz3{i+4});
      vector_update_subrange_lbits(&zghz3{i+4},zghz3{i},zghz3{i+1},zghz3{i+2},zghz3{i+3});
      {dst}=CONVERT_OF(fbits,lbits)(zghz3{i+4},true);
    }}"""


def setter(name, f):
    tag = encode(f.struct)
    check(len(f.pieces) in (1,2),"unsupported split update")
    if f.width == 128:
        (h,l), = f.pieces
        return f"""void {name}(struct {tag} *zcbz31, struct {tag} zv,uint64_t zx) {{
          __label__ end_function_1,end_block_exception_2,end_function_3;
          RECREATE(lbits)(&zghz31);
          {{ RECREATE(lbits)(&zghz33); COPY(lbits)(&zghz33,zv.zbits);
             {{ {limits(h,l,4)} RECREATE(lbits)(&zghz36);
                CONVERT_OF(lbits,fbits)(&zghz36,zx,UINT64_C({h-l+1}),true);
                vector_update_subrange_lbits(&zghz31,zghz33,zghz34,zghz35,zghz36); }}
          }}
          RECREATE({tag})(&zghz32); COPY({tag})(&zghz32,zv);
          COPY(lbits)(&((&zghz32)->zbits),zghz31);
          COPY({tag})((*(&zcbz31)),zghz32);
          end_function_1:; goto end_function_3;
          end_block_exception_2:; goto end_function_3;
          end_function_3:; }}"""
    left = "uint64_t zgaz31; zgaz31=zv.zbits;"
    if len(f.pieces) == 1:
        body = left+store(f.width,f.pieces[0],2,"zx","zgaz31","zgaz35")
    else:
        high, low = f.pieces
        top, bottom = high[0]-high[1]+1, low[0]-low[1]+1
        body = f"""uint64_t zgaz33;
            {{ {left} uint64_t zgaz32; zgaz32={bits("zx",top,bottom)};
               {store(f.width,high,2,"zgaz32","zgaz31","zgaz33")} }}
            uint64_t zgaz34; zgaz34={bits("zx",bottom,0)};
            {store(f.width,low,7,"zgaz34","zgaz33","zgaz35")}"""
    return f"""struct {tag} {name}(struct {tag} zv,uint64_t zx) {{
        __label__ end_function_1,end_block_exception_2;
        struct {tag} zghz31; uint64_t zgaz35; {{ {body} }}
        zghz31=zv; zghz31.zbits=zgaz35;
        end_function_1:; return zghz31;
        end_block_exception_2:;
        struct {tag} zcbz31={{.zbits=UINT64_C(0xdeadc0de)}}; return zcbz31; }}"""


def offset(text, result):
    """Evaluate only the nonfolded straight-line constant offset expression."""
    reader = ControlReader(text,True)
    code = reader.block()
    check(reader.peek() == "<end>", "trailing offset")
    local, cells = {}, {}
    def integer(v):
        check(type(v) is int and -2**63 <= v < 2**63,"nonconstant or overflow")
        return v
    def arg(e):
        if e[0] == "var":
            return integer(local[e[1]])
        check(e[:2] == ("call","INT64_C") and e[2][0][0] == "lit" and len(e[2]) == 1,"offset literal")
        return integer(int(e[2][0][1]))
    for op in code:
        if op[0] == "declare":
            check(op[2] == "int64_t" and re.fullmatch(r"zgaz3\d+",op[1]) and op[1] not in local,
                  "offset local")
            local[op[1]] = None
        elif op[0] == "assign":
            _,dst,e,_ = op
            check(local[dst] is None,"reassigned offset")
            if e[0] == "+":
                v = arg(e[1])+arg(e[2])
            else:
                check(e[:2] == ("call","CONVERT_OF:mach_int:sail_int"),"unexpected offset")
                (src,) = e[2]
                check(src[0] == "var","offset cell")
                v = cells[src[1]]
            local[dst] = integer(v)
        else:
            check(op[0] == "eval" and op[1][0] == "call","offset flow")
            _,fn,(ref,*args) = op[1]
            dst = ref[1]
            check(ref[0] == "ref" and re.fullmatch(r"zghz3\d+",dst),"offset scratch")
            if fn == "RECREATE:sail_int":
                check(not args and dst not in cells,"offset alias")
                cells[dst] = None
            elif fn == "CONVERT_OF:sail_int:mach_int":
                (src,) = args
                check(cells[dst] is None,"overwrite")
                cells[dst] = arg(src)
            else:
                a,b = args
                check(fn == "sub_int" and a[0] == b[0] == "var" and cells[dst] is None,"offset subtraction")
                cells[dst] = integer(cells[a[1]]) - integer(cells[b[1]])
    return integer(local[result]), len(code), tuple(local.values())


def fold(raw):
    pattern = (r"\{\n\s*int64_t \w+;.*?(\w+) = \(safe_rshift\(UINT64_MAX, 64 - 1\)"
               r" & \(zx >> (\w+)\)\);\n\s+\}")
    records = []
    def replace(m):
        value, size, slots = offset(m[0][:m.start(1)-m.start()]+"}",m[2])
        records.append((value,size,slots))
        return f"{m[1]}={bits('zx',1,value)};"
    text = re.sub(pattern,replace,raw.decode(),flags=re.S)
    # Include dead upper-bound temporaries. The two live shifts alone would
    # accept a change in the first subtraction, whose result is discarded.
    check(records == [(1,36,(1,1,0,1,1,0)),(0,72,(0,1,1,0,0,-1,0,1,1,0,1,0))],
          "incorrect split positions")
    return text.encode()


def runtime(packet):
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        code = read(lib/"sail.c",1<<20,"d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52")
    # Pin the actual runtime and require the operations the model relies on.
    def contains(fn, actions):
        m = re.search(rb"^\w+ "+re.escape(fn.encode())+rb"\([^{]*\)\s*\{(.*?)^\}",code,re.M|re.S)
        check(m, "missing runtime "+fn)
        body = re.sub(rb"/\*.*?\*/|//[^\n]*",b"",m[1],flags=re.S)
        actual = re.sub(rb"\s",b"",body)
        check(actual == re.sub(rb"\s",b"",actions.encode()), "runtime body "+fn)
    contains("safe_rshift","if (n>=64) {return 0ul;} else {return x >> n;}")
    contains("CONVERT_OF(lbits, fbits)",
             "rop->len=len; mpz_set_ui(*rop->bits,op & safe_rshift(UINT64_MAX,64-len));")
    contains("CONVERT_OF(fbits, lbits)","return mpz_get_ui(*op.bits);")
    contains("CONVERT_OF(sail_int, mach_int)","mpz_set_si(*rop,op);")
    contains("CONVERT_OF(mach_int, sail_int)","return mpz_get_si(op);")
    contains("sub_int","mpz_sub(*rop,op1,op2);")
    contains("COPY(lbits)","rop->len=op.len;mpz_set(*rop->bits,*op.bits);")
    contains("CREATE(lbits)","rop->bits=(mpz_t *)sail_malloc(sizeof(mpz_t));rop->len=0;mpz_init(*rop->bits);")
    contains("RECREATE(lbits)","rop->len=0;mpz_set_ui(*rop->bits,0);")
    contains("KILL(lbits)","mpz_clear(*rop->bits);sail_free(rop->bits);")
    contains("CREATE(sail_int)","mpz_init(*rop);")
    contains("RECREATE(sail_int)","mpz_set_ui(*rop,0);")
    contains("KILL(sail_int)","mpz_clear(*rop);")
    contains("normalize_lbits","""mpz_set_ui(sail_lib_tmp1,1);
      mpz_mul_2exp(sail_lib_tmp1,sail_lib_tmp1,rop->len);
      mpz_sub_ui(sail_lib_tmp1,sail_lib_tmp1,1);mpz_and(*rop->bits,*rop->bits,sail_lib_tmp1);""")
    prefix = "uint64_t n=mpz_get_ui(n_mpz); uint64_t m=mpz_get_ui(m_mpz);"
    contains("vector_subrange_lbits",prefix+"""rop->len=n-(m-1ul);
      mpz_fdiv_q_2exp(*rop->bits,*op.bits,m);normalize_lbits(rop);""")
    contains("vector_update_subrange_lbits",prefix+"""
      mpz_set(*rop->bits,*op.bits);rop->len=op.len;
      for(uint64_t i=0;i<n-(m-1ul);i++){
        if(mpz_tstbit(*slice.bits,i)){mpz_setbit(*rop->bits,i+m);}
        else{mpz_clrbit(*rop->bits,i+m);}
      }""")
    return digest(code)


def project_cells(raw, items):
    cells = {v:[] for _,v in items}
    for line in raw.decode().splitlines():
        names = [v for v in re.findall(r"\bzghz3\d+\b",line) if v in cells]
        if not names:
            continue
        check(len(set(names)) == len(names), "aliased operands")
        line = line.strip()
        if line.startswith("RECREATE("):
            (a,) = names
            cells[a].append("reset")
        elif line.startswith(("vector_update_subrange_lbits(","vector_subrange_lbits(","sub_int(")):
            a, *args = names
            check(len(args) == (4 if line.startswith("vector_update") else
                                 3 if line.startswith("vector_subrange") else 2), "missing input")
            for v in args:
                cells[v].append("read")
            cells[a].append("store")
        elif line.startswith("COPY(lbits)(&((&"):
            a,b = names
            cells[b].append("read")
            cells[a].append("replace")
        elif line.startswith(("COPY(","CONVERT_OF(")) and ")(&zghz" in line:
            (a,) = names
            cells[a].append("store")
        else:
            check(" = CONVERT_OF(" in line or (line.startswith("COPY(") and "((*(&zcbz" in line),
                  "unknown scratch use "+line)
            (a,) = names
            cells[a].append("read")
    return cells


def lifecycle(code, names, fields):
    """Match declared storage, all scratch creations, resets and releases."""
    types = {encode(f.struct):f.width for f in fields.values()}
    structs = dict(re.findall(rb"^struct (\w+) \{(\w+) zbits;\};$",code,re.M))
    for tag, width in types.items():
        check(structs[tag.encode()] == (b"lbits" if width == 128 else b"uint64_t"),"wrong carrier")
        if width == 128:
            for op in ("CREATE","RECREATE","KILL"):
                check(f"""static void {op}({tag})(struct {tag} *op) {{
  {op}(lbits)(&op->zbits);
}}""".encode() in code, "wrong structure lifetime")
            check(f"""static void COPY({tag})(struct {tag} *rop, const struct {tag} op) {{
  COPY(lbits)(&rop->zbits, op.zbits);
}}""".encode() in code, "wrong structure copy")
    declared = Counter((ty.decode(),v.decode()) for ty,v in re.findall(
        rb"^(?:struct )?(\w+) (zghz3\d+);$",code,re.M))
    hooks = {k.decode():v for k,v in re.findall(
        rb"^void ((?:startup|finish)_z_(?:get|update)_\w+)\(void\)\n\{\n([^}]*)\}",code,re.M)}
    refs = Counter(k.decode() for k in re.findall(rb"\b((?:startup|finish)_z_(?:get|update)_\w+)\b",code))
    check(refs == Counter({k:2 for k in hooks}),"extra lifetime hook reference")
    def calls(fn, prefix):
        start = code.index(b"\nvoid "+fn+b"(void)\n{")
        body = code[start:code.index(b"\n}",start)]
        return Counter(k.decode() for k in re.findall(
            rb"^  "+prefix+rb"_(z_(?:get|update)_\w+)\(\);$",body,re.M))
    start, stop = calls(b"model_init",b"startup"), calls(b"model_fini",b"finish")
    used, touched = {}, set()
    occurrences = Counter(re.findall(rb"\bzghz3\d+\b",code))
    for k,raw in names.items():
        items = [(t.decode(),v.decode()) for t,v in re.findall(rb"RECREATE\((\w+)\)\(&(\w+)\);",raw)]
        if not items:
            continue
        touched.add(k)
        projected = project_cells(raw, items)
        for t,v in items:
            check(declared[(t,v)] == 1 and v not in used,"bad scratch lifetime "+v)
            # One declaration and the two lifetime hooks account for every
            # reference outside the owner. Check the entire translation unit.
            check(occurrences[v.encode()] == len(projected[v])+3, "scratch escaped "+v)
            check(projected[v] == (["reset","store","replace","read"] if t.startswith("z")
                                    else ["reset","store","read"]), "unknown lifetime trace")
            used[v] = [k,t,projected[v]]
        for prefix, op in (("startup","CREATE"), ("finish","KILL")):
            body = hooks.pop(prefix+"_"+k).decode()
            pairs = re.findall(op+r"\((\w+)\)\(&(\w+)\);",body)
            check(Counter(pairs)==Counter(items) and
                  not re.sub(op+r"\((\w+)\)\(&(\w+)\);","",body).strip(),"bad scratch hook")
    check(not hooks and start == stop == Counter(touched), "missing lifetime hook")
    return dict(structs=len(types),managed=len(touched),scratch=len(used),cells=used)


def scan(code, fields, control=False):
    spans = edges.census.index(code)
    names = {k:code[sl] for k,sl in spans.items() if k.startswith(("z_get_","z_update_"))}
    check(len(names) == 1957 + 2*control, "changed accessor count")
    rows = {}
    for k,raw in names.items():
        _,kind,suffix = k.split("_",2)
        field = fields[suffix]
        if control and k == SPLIT:
            raw = fold(raw)
        template = (setter if kind == "update" else getter)(k,field)
        correspond(template.encode(),raw)
        rows[k] = field
    return rows, names, dict(lifecycle=lifecycle(code,names,rows),
        bodies={k:digest(v) for k,v in names.items()},
        widths=dict(Counter(f"{k.split('_')[1]}{f.width}" for k,f in rows.items())))


STOCK = "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748"
MODELS = dict(zip((*barrier.BUILDS,"stock"),(*barrier.MODELS,STOCK)))


def extract(packet, arm):
    fields = source(packet)
    meta = dict(runtime=runtime(packet), source=len(fields), models={})
    normalized, originals = {}, {}
    for kind,pin in MODELS.items():
        path = (packet/"toolchain/arm-v9.4-a/armv9.c" if kind == "stock" else
                arm/"compiler"/kind/"arm-v9.4-a/c/armv9.c")
        code = read(path,512<<20,pin)
        rows, names, info = scan(code,fields,kind=="no-fold")
        info["model"] = pin
        meta["models"][kind] = info
        normalized[kind] = rows
        originals[kind] = names
        print(kind,info["widths"],info["lifecycle"]["scratch"],flush=True)
        del code
    fixed = normalized["fixed"]
    check(fixed == normalized["stock"] and
          normalized["no-fold"].keys() - fixed.keys() ==
          {"z_get_MDCR_EL2_Type_EBWE","z_get_MDSCR_EL1_Type_EMBWE"} and
          fixed.items() <= normalized["no-fold"].items(),"different layouts")
    return meta, normalized, originals


def table(rows):
    head = ["import RegisterAccess", "namespace NiuePay.RegisterSlice",
            "set_option maxRecDepth 32000", "set_option maxHeartbeats 8000000"]
    pages = []
    data = sorted(rows.items())
    for j in range(0,len(data),64):
        here = data[j:j+64]
        entries = []
        for name,f in here:
            left, *right = [f"⟨{h},{l}⟩" for h,l in f.pieces]
            tail = ("some "+right[0]) if right else "none"
            setter_flag = "true" if name.startswith("z_update_") else "false"
            entries.append(f'⟨"{name}",{setter_flag},⟨{f.width},{left},{tail}⟩⟩')
        tag = "page"+str(len(pages))
        pages.append(tag)
        head.extend([f"def {tag} : List Entry := [\n  "+",\n  ".join(entries)+"]",
                     f"theorem {tag}_test : {tag}.all (fun e => e.layout.test) = true := by rfl"])
    head.extend(["def inventory := ["+",".join(pages)+"]",
                 "theorem covered (p : List Entry) (hp : p ∈ inventory) : ∀ e ∈ p, e.correct := by",
                 "  apply rows", "  simp only [inventory,List.mem_cons,List.not_mem_nil,or_false] at hp",
                 "  rcases hp with "+" | ".join("rfl" for _ in pages)])
    head.extend("  · exact "+p+"_test" for p in pages)
    return "\n".join(head+["#print axioms covered","end NiuePay.RegisterSlice",""])


def modules(rows):
    return {"RegisterSequence":(HERE/"RegisterSequence.lean").read_text(),
            "RegisterRoundTrip":(HERE/"RegisterRoundTrip.lean").read_text(),
            "RegisterLifetime":(HERE/"RegisterLifetime.lean").read_text(),
            "RegisterCell":(HERE/"RegisterCell.lean").read_text(),
            "RegisterSlice":(HERE/"RegisterSlice.lean").read_text(),
            "RegisterAccess":(HERE/"RegisterAccess.lean").read_text(),
            "RegisterTable":table(rows)}


def mutations(rows, bodies, control):
    def refuse(name, bad):
        try:
            if name == SPLIT and control:
                bad = fold(bad)
            correspond(pattern,bad)
        except (ValueError, KeyError):
            return
        raise ValueError("accepted changed field "+name)
    positions = aliases = 0
    for name,f in sorted(rows.items()):
        pattern = (setter if name.startswith("z_update_") else getter)(name,f).encode()
        body = bodies[name]
        offsets = list(re.finditer(rb"(?<!U)INT64_C\((\d+)\)",body))
        check(offsets, "missing position "+name)
        # The last low endpoint is live even in the unfolded split update.
        def flipped(m):
            return body[:m.start(1)] + str(int(m[1])^1).encode() + body[m.end(1):]
        refuse(name,flipped(offsets[-1]))
        if control and name == SPLIT:
            refuse(name,flipped(offsets[0]))
        positions += 1
        cells = re.findall(rb"RECREATE\(\w+\)\(&(zghz3\d+)\);",body)
        if cells:
            # Collapse two cells with the same C type. Use word boundaries
            # to avoid also rewriting a longer generated name.
            a,b = re.findall(rb"RECREATE\(sail_int\)\(&(zghz3\d+)\);",body)[:2]
            refuse(name,re.sub(rb"\b"+b+rb"\b",a,body))
            aliases += 1
    return dict(position=positions,alias=aliases,unused=int(control))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--arm",type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=2)
    p.add_argument("--objects",type=Path,nargs=3,metavar=("FIXED","NO_FOLD","STOCK"))
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    meta, layouts, bodies = extract(a.packet,a.arm)
    files = modules(layouts["no-fold"])
    if a.archive:
        saved = json.loads(read(a.archive/"report.json", 8<<20,PIN))
        logs = saved["logs"]
        builds = {k: {n:v[n] for n in ("object","program")} for k,v in saved["native"].items()}
        for k,s in files.items():
            check(read(a.archive/(k+".lean"),1<<20) == s.encode(),"changed theorem input")
    else:
        check(a.lean_bin and a.objects and a.gmp, "supply --lean-bin, --objects and --gmp")
        a.out.mkdir()
        builds = {k:trials.run(a.packet,layouts[k],k,obj,a.gmp.resolve(),a.clang,a.out)
                  for k,obj in zip(MODELS,a.objects,strict=True)}
        with TemporaryDirectory() as tmp:
            logs = edges.audit.replay(files,Path(tmp).resolve()/"proof",a.lean_bin.resolve(),a.jobs)
    result = summarize(meta,layouts,bodies,files,logs,builds,a.archive or a.out)
    if a.archive:
        check(saved == result,"changed register evidence")
        print("Matched 1,959 distinct helpers, 659,094 native calls and 23 proof checks offline.")
    else:
        save(a.out,result,files)


def summarize(meta, layouts, bodies, files, logs, builds, root):
    count = edges.audit.verified(files, logs)
    check(count == 23 and set(builds) == MODELS.keys(), "different proof or native checks")
    native = {k:trials.verify(rows,k,builds[k],root) for k,rows in layouts.items()}
    check(sum(v["trials"] for v in native.values()) == 659094 and
          native["stock"]["outputs"] == native["fixed"]["outputs"], "wrong observations")
    controls = {k:mutations(rows,bodies[k],k == "no-fold") for k,rows in layouts.items()}
    check(sum(v["position"] for v in controls.values()) == 5873 and
          all(v["alias"] == 496 for v in controls.values()),"lost edits")
    return dict(**meta, native=native, logs=logs, controls=controls, proof_checks=count,
                modules={k:digest(v.encode()) for k,v in files.items()})


def save(root, report, files):
    for k,s in files.items():
        (root/(k+".lean")).write_text(s)
    gen.write(root/"report.json",report)
    print(report["controls"],"register report",gen.file_sha(root/"report.json"))


if __name__ == "__main__":
    main()
