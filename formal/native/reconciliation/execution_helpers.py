#!/usr/bin/env python3
"""Bind the helper-value and allowed-choice proof to all 372 remaining helper positions."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import execution_helpers_paths as path
import operand_proofs as proof
import execution_dimensions as dims
import terminal_boot as bank

abi, base = dims.abi, dims.parent
check, read, trace = dims.check, dims.read, base.operand
HERE = Path(__file__).resolve().parent
REPORT = "fb95ae6a851769363ae340701c954ffc148f21227e7a77e099f52ccdf69d1d6d"
TAG = {"reg_shift":"regShift","decode_shift":"shift","reg_extend":"regExtend",
       "rounding":"rounding","fp_rm":"rm"}
KEYS = {"regShift":"DecodeRegShift","shift":"DecodeShift","regExtend":"DecodeRegExtend",
        "rounding":"FPDecodeRounding","rm":"FPDecodeRM"}
CHOICE = ("undefined","undefined_enum")


def digest(raw):
    return sha256(raw).hexdigest()


def canonical(obj):
    return (json.dumps(obj,sort_keys=True,separators=(",",":"))+"\n").encode()


def read_helpers(text,model,index):
    sail = {}
    for k in path.BOTH:
        body, = re.findall(r"^function "+k+r" [^=\n]+ = \{.*?^}",text,re.M|re.S)
        sail[k] = body
    c = {k:model[index["z"+k]].decode() for k in path.BOTH+path.EXTRA}
    choice = "function __UNKNOWN_integer() : unit -> int = undefined\n"
    simple = ("function Ones(n) = sail_ones(n)","function Zeros(n) = sail_zeros(n)",
              "function ReservedEncoding() = throw(Error_ReservedEncoding())",choice)
    check(all(text.count(s) == 1 for s in simple),"source primitives changed")
    fpcr, = re.findall(r"^bitfield FPCRType : bits\(64\) =\s+\{([^}]+)\}",text,re.M)
    check("RMode : 23..22," in fpcr,"wrong FPCR slice")
    reserved = b"""unit zReservedEncoding(unit zgsz31) {
       __label__ end_function_1,end_block_exception_2;
       unit zcbz31; struct zexception zgaz31; CREATE(zexception)(&zgaz31);
       zError_ReservedEncoding(&zgaz31,UNIT);COPY(zexception)(current_exception,zgaz31);
       have_exception=true;
       COPY(sail_string)(throw_location,"src/prelude.sail:292.30-292.61");
       KILL(zexception)(&zgaz31);goto end_block_exception_2;
       KILL(zexception)(&zgaz31);
       end_function_1:;return zcbz31;end_block_exception_2:;return UNIT;}"""
    abi.census.correspond(reserved, model[index["zReservedEncoding"]])
    enums = {}
    for k in path.ENUMS:
        names, = re.findall(r"^enum "+k+r" = \{([^}]+)\}",text,re.M)
        expected = [n.strip() for n in names.split(",")]
        expected_c = ("enum z"+k+" { "+", ".join("z"+v for v in expected)+" };").encode()
        check(model.count(expected_c)==1 and len(set(expected)) == len(expected),"wrong enum "+k)
        enums[k] = expected
    check(enums["SRType"][0] == "SRType_LSL" and len(enums["SRType"]) == 5,"wrong choice")
    return sail,c,enums


def field(pair):
    lo,n = pair
    check(0 < n and 0 <= lo < lo+n <= 32,"bad field")
    return f"⟨{lo},{n},by decide,by decide⟩"


def piece(expr,fields):
    op,*args = expr
    if op == "id":
        return "(.field "+field(fields[args[0]])+")"
    if op == "lit":
        check(args[0] in ("0b0","0b1"), "unexpected bit literal")
        return f"(.literal 1 {int(args[0],0)} (by decide))"
    check(op == "concat","unsupported selector "+op)
    return "(.join "+piece(args[0],fields)+" "+piece(args[1],fields)+")"


def selector(expr,fields):
    if expr[0] == "concat" and expr[1][0] == "bit":
        def part(node):
            op,ref,i = node
            check(op == "bit" and ref[0] == "id","unsupported part")
            return f"⟨{field(fields[ref[1]])},{i},1,by decide,by decide⟩"
        hi,lo = expr[1:]
        inv = lo[0] == "not_vec"
        second = lo[1] if inv else lo
        return f"(.pair {part(hi)} {part(second)} (by decide) {str(inv).lower()})"
    return f"(.assembled {piece(expr,fields)} (by decide))"


def binding(row,ctx):
    k,i,j,x,y,kind,a,b = row
    op,*arg = a
    s,t,fields,typ,raw = ctx
    if kind == "anonymous":
        aa,bb = trace.trace(s,t,x,y,i)
    else:
        named = trace.named_binding(s,t,x,y,i,{abi.encode(k):v[1] for k,v in fields.items()})
        check(named == kind,"unexpected binding")
        aa,bb = trace.named_tree(s,t,x,y,i)
    check(json.loads(canonical([aa,bb])) == [a,b],"different writer tree")
    def sel(index):
        return selector(arg[index],fields)
    expected = {"undefined":"sail_int","undefined_enum":"enum zSRType","asl":"sail_int",
                "vfp_imm":"sbits","round_mode":"enum zFPRounding","fp_rm":"enum zFPRounding",
                "rounding":"enum zFPRounding","reg_shift":"enum zSRType",
                "reg_extend":"enum zExtendType","decode_shift":"enum zShiftType"}.get(op,"uint64_t")
    check(typ[j] == expected,"unexpected argument carrier")
    if op == "undefined":
        check(b == ["lit","0"] and s.bindings[x] in (["undefined"],["__UNKNOWN_integer()"]),"integer choice")
        return ".unknownInt"
    if op == "undefined_enum":
        check(b == ["undefined_enum","zundefined_SRType"] and s.initial[x] == "SRType","enum choice")
        return ".unknownShift"
    if op == "carry":
        return ".carry"
    if op == "round_mode":
        check(arg == [["fpcr"]],"wrong rounding source")
        return ".current"
    if op in TAG:
        return f".lookup .{TAG[op]} {sel(0)}"
    if op in ("a32_imm","t32_imm"):
        return f".immediate {str(op == 't32_imm').lower()} {sel(0)}"
    if op == "simd_imm":
        fail = re.search(r"zAdvSIMDExpandImm\([^;]+\);\s+if \(have_exception\) \{  goto "
                         r"(end_block_exception_\d+);  }",raw)
        check(fail and re.search(fail[1]+r": ;\s+return UNIT;\s*}\s*$",raw),"unbound helper error exit")
        return f".simd {sel(0)} {sel(1)} {sel(2)}"
    if op == "asl":
        check(arg[1] == ["id","is_unsigned"],"unsigned flag")
        literal, = s.bindings["is_unsigned"]
        check(literal in ("false","true") and
              t.tree("zis_unsigned",t.calls[i]) == ("bool",literal),"signedness")
        check(re.search(r"zis_unsigned = "+literal+r";[^;]+;[\s\S]+?zasl_Int\([^;]+zis_unsigned\);",
                        raw),"late signedness")
        return f".byte {literal} {sel(0)}"
    check(op == "vfp_imm","unsupported helper")
    fixed = arg[1] == ["id","datasize"]
    if not fixed:
        check(arg[1] == ["id","esize"] and s.expression("esize") ==
              ("shl",("lit","8"),("unsigned",("id","size"))) and
              t.tree("zesizze",t.calls[i]) == ("shl",("lit","8"),("unsigned",("id","zsizze"))),
              "wrong VFP width")
        scalable_width(s.text,raw)
    else:
        fixed_width(s.text,raw)
    size = selector(["id","ftype" if fixed else "size"],fields)
    return f".vector {str(fixed).lower()} {size} {sel(0)}"


def c_width(raw,prefix,pattern):
    # Tie exception, copy and destination to one header and return label.
    block, = re.findall(prefix,raw,re.S)
    label, = re.findall(r"(end_block_exception_\d+): ;\s+return UNIT;\s*}\s*$",raw)
    check("goto "+label+";" in block,"unbound width error")
    abi.census.correspond(pattern.encode(),block.encode())


def scalable_width(text,raw):
    check("if size == 0b00 then { throw(Error_Undefined()) }; let 'esize = (8 << UInt(size));"
          in " ".join(text.split()),"source width rejection")
    c_width(raw,r"bool zgaz3\d+;\s+zgaz3\d+ = \(zsizze == .*?shl_mach_int\([^;]+;",r"""
        bool zgaz31; zgaz31 = (zsizze == UINT64_C(0b00));
        unit zgsz31;
        if (zgaz31) {
          struct zexception zgaz32; CREATE(zexception)(&zgaz32);
          zError_Undefined(&zgaz32, UNIT);
          COPY(zexception)(current_exception, zgaz32); have_exception = true;
          COPY(sail_string)(throw_location,"@");
          KILL(zexception)(&zgaz32); goto end_block_exception_1;
          KILL(zexception)(&zgaz32);
        } else { zgsz31 = UNIT; }
        }
        int64_t zgaz33;
        {
          int64_t zgaz34;
          {
            RECREATE(lbits)(&zghz31);
            CONVERT_OF(lbits, fbits)(&zghz31,zsizze,UINT64_C(2),true);
            RECREATE(sail_int)(&zghz32);
            sail_unsigned(&zghz32,zghz31);
            zgaz34 = CONVERT_OF(mach_int,sail_int)(zghz32);
          }
          zgaz33 = shl_mach_int(INT64_C(8),zgaz34);""".replace('"@"',
          re.search(r'"src/instrs64_sve\.sail:(?:23461|23399)\.8-\d+\.32"',raw)[0]))


def fixed_width(text,raw):
    check(" ".join(text.split()) == " ".join("""
        let 'd = UInt(Rd); datasize : {16, 32, 64} = 16;
        match ftype {
          0b00 => { datasize = 32 }, 0b01 => { datasize = 64 },
          0b10 => { throw(Error_Undefined()) },
          0b11 => { if HaveFP16Ext() then { datasize = 16 } else { throw(Error_Undefined()) } }
        };
        let 'datasize = datasize;
        let imm : bits('datasize) = VFPExpandImm(imm8, datasize);
        execute_aarch64_instrs_float_move_fp_imm(d, datasize, imm)
        """.split()),"source width arms")
    c_width(raw,r"int64_t zdatasizze;.*?zVFPExpandImm\([^;]+;",r"""
        int64_t zdatasizze; zdatasizze = INT64_C(16);
        {
          __label__ case_1,case_2,case_3,case_4,finish_match_1;
          unit zgsz31;
          {
            uint64_t zb__0; zb__0 = zftype; bool zgsz32;
            zgsz32 = (zb__0 == UINT64_C(0b00));
            if (!(zgsz32)) { goto case_1; }
            zdatasizze = INT64_C(32); zgsz31 = UNIT; goto finish_match_1;
          }
          case_1: ;
          {
            uint64_t zb__1; zb__1 = zftype; bool zgsz33;
            zgsz33 = (zb__1 == UINT64_C(0b01));
            if (!(zgsz33)) { goto case_2; }
            zdatasizze = INT64_C(64); zgsz31 = UNIT; goto finish_match_1;
          }
          case_2: ;
          {
            uint64_t zb__2; zb__2 = zftype; bool zgsz34;
            zgsz34 = (zb__2 == UINT64_C(0b10));
            if (!(zgsz34)) { goto case_3; }
            struct zexception zgaz31; CREATE(zexception)(&zgaz31);
            zError_Undefined(&zgaz31,UNIT);
            COPY(zexception)(current_exception,zgaz31); have_exception = true;
            COPY(sail_string)(throw_location,"src/instrs64.sail:19738.10-19738.34");
            KILL(zexception)(&zgaz31); goto end_block_exception_1;
            KILL(zexception)(&zgaz31); goto finish_match_1;
          }
          case_3: ;
          { zdatasizze = INT64_C(16); zgsz31 = UNIT; goto finish_match_1; }
          case_4: ; finish_match_1: ;
          unit zgsz35; zgsz35=zgsz31;
        }
        unit zgsz36;
        {
          int64_t zdatasizzeshadowz31; zdatasizzeshadowz31 = zdatasizze;
          sbits zimm; zimm = zVFPExpandImm(zimm8,zdatasizzeshadowz31);""")


def inputs(packet,arm,root):
    rows = [r[:8] for r in dims.open_positions(arm,root) if r[8] == "helpers"]
    check(len(rows) == 372 and len({r[0] for r in rows}) == 236,"wrong helper set")
    _,files = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    signatures = json.loads(files["signatures.json"])
    sites = json.loads(files["sites.json"])
    _,dispatch = dims.pinned(arm/"compiler/formals",abi.dec.REPORT)
    slices = json.loads(dispatch["bindings.json"])
    inputdir = packet/"inputs/new/arm-v9.4-a"
    data = {k:read(inputdir/k,12<<20,h).decode()
            for k,h in abi.source.pin.arm(inputdir,"new")[0]["inputs"]}
    source = "\n".join(data.values())
    check(source.count("function HaveFP16Ext() = true\n") == 1,"unexpected FP16 helper")
    instr = {k:data[k] for k in abi.source.INSTRUCTIONS}
    _,callers = abi.source_syntax(instr)
    selectors = abi.dec.read_source(instr)
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    features = json.loads(read(root/"feature-bank/report.json",1<<20,bank.FEATURES))
    check(source.count("function HaveAArch32() = true\n") == 1 and
          features["model"] == abi.dec.MODEL and
          features["features"][4:8] == ["FEAT_AA64EL"+str(i) for i in range(4)],"A64 feature order")
    for key in ("zIsFeatureImplemented","znum_of_Feature"):
        check(digest(model[spans[key]]) == features["fragments"][key],"feature helper "+key)
    for key,pin in features["modules"].items():
        read(root/"feature-bank"/(key+".lean"),2<<20,pin)
    helpers = read_helpers(source,model,spans)
    decoders = {}
    for k in sorted(set(r[0] for r in rows)):
        target,xs,body = callers[k]
        original = sites[k]
        check(target == original["target"] and
              xs == [a for a,_,_ in original["calls"]]+original["pruned"],"unbound site")
        entry = selectors[k]
        check(abi.dec.shape(entry.args) == entry.pattern and
              slices[k]["slices"] == list(map(list,entry.slices)),"dispatch input")
        fields = dict(zip(entry.args,entry.slices,strict=True))
        code = model[spans[k]].decode()
        check(abi.head(code,k)[0] == ", ".join("uint64_t "+abi.encode(n) for n in fields),
              "wrong decoder entry")
        types = [a[3] for a in signatures[target]["parameters"]]
        decoders[k] = body,fields,types,code
    return rows,helpers,decoders,model


def context(body,fields,types,code):
    s = trace.Sail(body)
    t = trace.Target(code,{abi.encode(k):n for k,(_,n) in fields.items()}|s.widths)
    return s,t,fields,types,code


def bindings(rows,decoders):
    contexts = {k:context(*v) for k,v in decoders.items()}
    return [binding(row,contexts[row[0]]) for row in rows]


def project(sail,c):
    s = path.Machine(False,{k:path.parse(v,k,False) for k,v in sail.items()})
    t = path.Machine(True,{k:path.parse(v,k,True) for k,v in c.items()})
    enum,imm = path.project(s,t)
    return enum,imm,[s.count,t.count]



def table(rows,rules,enums,tags,patterns):
    lines = ["import ExecutionHelpers","namespace NiuePay.ExecutionHelpers",
             "set_option maxRecDepth 65536","set_option maxHeartbeats 16000000"]
    def arr(xs):
        return "["+",".join(xs)+"]"
    wires = {}
    def pattern(p):
        if p == "reserved":
            return "[]"
        key = tuple(p)
        if key not in wires:
            label = f"wire{len(wires)}"
            wires[key] = label
            lines.append(f"def {label} : Pattern := "+arr(map(str,p)))
        return wires[key]

    for i,bank in enumerate(("fromSail","fromC")):
        arms = []
        for k,name in KEYS.items():
            order = [pair[i] for pair in tags[name]]
            cells = [enums[v.split("_",1)[0]].index(v) for v in order]
            arms.append(f"    | .{k} => "+arr(map(str,cells)))
        def view(name):
            return arr(pattern(v[i]) for v in patterns[name])
        def simd(name):
            def cell(p):
                return "none" if p == "assertion" else "(some "+pattern(p)+")"
            return arr(cell(v[i]) for v in patterns["AdvSIMDExpandImm"+name])
        pieces = [f"def {bank} : Tables where","  tags := fun k => match k with",*arms,
                  "  arm := "+view("A32ExpandImm"),"  thumb := "+view("T32ExpandImm"),
                  "  vector := "+view("VFPExpandImm"),
                  "  simd := fun a support => if a then "+simd("1"),
                  "    else if support then "+simd("0"),
                  "    else "+simd("blocked")]
        lines.extend(pieces)
    unique = {}
    sites = []
    for row,rule in zip(rows,rules,strict=True):
        if rule not in unique:
            s = f"rule{len(unique)}"
            unique[rule] = s
            lines.append("def "+s+" : Rule := "+rule)
        k,i,j = row[:3]
        sites.append(f'  ⟨"{k}",{i},{j},{unique[rule]}⟩')
    lines.extend(["structure Position where","  decoder : String","  call : Nat","  argument : Nat",
                  "  rule : Rule","def sites : List Position := [",",\n".join(sites)+"]",THEOREMS])
    return "\n".join(lines)


THEOREMS = """
theorem paired : fromC = fromSail := by rfl
theorem size : sites.length = 372 ∧
    (sites.filter (fun p => deterministic p.rule)).length = 270 := by decide
theorem valid_sites : sites.all (fun p => valid fromSail p.rule) = true := by decide

theorem every_site (p : Position) (atSite : p ∈ sites) (s : State) (u : Choices) :
    run true fromC s u p.rule = run false fromSail s emittedChoice p.rule ∧
    run true fromC s u p.rule ≠ .missing := by
  have eq := selected_eq _ _ paired s p.rule u
  refine ⟨eq,?_⟩
  rw [eq]
  exact complete _ _ _ _ (List.all_eq_true.mp valid_sites p atSite)

theorem fixed_value (p : Position) (atSite : p ∈ sites) (s : State) (u v : Choices)
    (det : deterministic p.rule) :
    run true fromC s u p.rule = run false fromSail s v p.rule :=
  (every_site p atSite s u).1.trans (independent _ _ _ _ _ det)

theorem allowed_value (p : Position) (atSite : p ∈ sites) (s : State) :
    ∃ choice, ∀ u, run true fromC s u p.rule = run false fromSail s choice p.rule :=
  ⟨emittedChoice,fun u => (every_site p atSite s u).1⟩

example : (fromC.simd true true)[31]? = some (some []) := by rfl
example : (fromC.simd false false)[31]? = some none := by rfl
example : (fromC.simd false true)[31]? ≠ some (some []) := by decide
example : (fromC.tags .regExtend)[0]? = some 4 := by rfl
example : (fromC.tags .rm)[0]? ≠ (fromC.tags .rounding)[0]? := by decide

#print axioms paired
#print axioms size
#print axioms valid_sites
#print axioms every_site
#print axioms fixed_value
#print axioms allowed_value
end NiuePay.ExecutionHelpers
"""


def controls(sail,c,rows,decoders):
    results = {}
    def reject(label,fn,*args):
        try:
            fn(*args)
        except ValueError as e:
            results[label] = str(e).split(":")[0]
        else:
            raise ValueError("accepted mutation "+label)
    def edit(text,old,new):
        check(old in text and old != new,"inactive mutation "+old)
        return text.replace(old,new,1)

    for key,old,new in [
            ("DecodeRegShift","SRType_ROR","SRType_ASR"),
            ("DecodeRegExtend","ExtendType_UXTB","ExtendType_SXTB"),
            ("DecodeShift","ShiftType_ROR","ShiftType_LSL"),
            ("FPDecodeRounding","FPRounding_POSINF","FPRounding_NEGINF"),
            ("FPDecodeRM","FPRounding_POSINF","FPRounding_NEGINF"),
            ("asl_Int","SInt(x)","UInt(x)"),
            ("A32ExpandImm_C","2 * UInt","1 * UInt"),
            ("T32ExpandImm_C","0b1 @ imm12","0b0 @ imm12"),
            ("AdvSIMDExpandImm","UsingAArch32()","false"),
            ("VFPExpandImm","imm8[7]","imm8[6]"),
            ("HaveAArch64","FEAT_AA64EL0","FEAT_AA64EL3"),
            ("__get_FPCR","0x370000","0x770000")]:
        changed = {**sail,key:edit(sail[key],old,new)}
        reject("Sail "+key,project,changed,c)
    for key,old,new in [
            ("DecodeRegShift","zSRType_ROR","zSRType_ASR"),
            ("DecodeRegExtend","zExtendType_SXTW","zExtendType_SXTB"),
            ("DecodeShift","zShiftType_ROR","zShiftType_LSL"),
            ("FPDecodeRounding","zFPRounding_ZERO","zFPRounding_NEGINF"),
            ("FPDecodeRM","zFPRounding_POSINF","zFPRounding_NEGINF"),
            ("undefined_SRType","zSRType_LSL","zSRType_LSR"),
            ("asl_Int","sail_signed(","sail_unsigned("),
            ("A32ExpandImm_C","INT64_C(2)","INT64_C(1)"),
            ("T32ExpandImm_C","UINT64_C(0b1) << 7","UINT64_C(0b0) << 7"),
            ("VFPExpandImm","zimm8 >> INT64_C(7)","zimm8 >> INT64_C(6)"),
            ("AdvSIMDExpandImm","zcmode >> INT64_C(1)","zcmode >> INT64_C(2)"),
            ("AdvSIMDExpandImm","if (have_exception)","if (false)"),
            ("HaveAArch64","zFEAT_AA64EL3","zFEAT_AA64EL2"),
            ("_get_FPCRType_RMode","INT64_C(22)","INT64_C(21)")]:
        changed = {**c,key:edit(c[key],old,new)}
        reject("C "+key+" "+old,project,sail,changed)
    fixed = next(v for k,v in decoders.items() if k.startswith("zdecode_fmov_float_imm"))
    scalable = decoders["zdecode_FDUP_Z_I__"]
    for action,case,src,cbit in [
            (fixed_width,fixed,"0b10","0b10"),(scalable_width,scalable,"0b00","0b00")]:
        reject("Sail "+action.__name__,action,edit(case[0],src,"0b01"),case[3])
        reject("C "+action.__name__,action,case[0],edit(case[3],cbit,"0b01"))
    ctx = {k:context(*v) for k,v in decoders.items()}
    for row in rows:
        try:
            binding([*row[:-1],["lit","1"]],ctx[row[0]])
        except ValueError as e:
            check(str(e) == "different writer tree","wrong rejection")
        else:
            raise ValueError("accepted changed argument")
    return results


def options():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","root"):
        p.add_argument("--"+name,type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    for name in ("object","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    if a.out and not (a.object and a.gmp and a.lean_bin):
        p.error("fresh replay requires --object, --gmp and --lean-bin")
    return a


def main():
    a = options()
    runtime = base.values.runtime(a.packet)
    rows,helpers,decoders,model = inputs(a.packet,a.arm,a.root)
    sail,c,orders = helpers
    rules = bindings(rows,decoders)
    enum,imm,visits = project(sail,c)
    edits = controls(sail,c,rows,decoders)
    positions = [list(r[:3]) for r in rows]
    choices = [list(r[:3]) for r in rows if r[6][0] in CHOICE]
    fixed = [list(r[:3]) for r in rows if r[6][0] not in CHOICE]
    counts = Counter(r[6][0] for r in rows)
    check(len(set(map(tuple,positions))) == 372 and len(fixed) == 270 and
          len(choices) == 102 and len(set(rules)) == 26,"incomplete sites")
    check(len(edits) == 30 and sum(len(v) for v in enum.values()) == 24 and
          sum(len(v) for v in imm.values()) == 163,"incomplete projection")
    _,old = dims.pinned(a.root/"execution-operands",base.REPORT)
    files = {k:(HERE/(k+".lean")).read_text() for k in ["ExecutionOperands","ExecutionHelpers"]}
    check(files["ExecutionOperands"].encode() == old["ExecutionOperands.lean"],"changed base proof")
    files["HelperRows"] = table(rows,rules,orders,enum,imm)
    harness = proof.trial_driver("helpers",model,bank.reset.abi(model))
    expected = proof.run_checker("reconciliation/operand_trials",["wires"],
                                 [proof.serialized([orders,enum,imm])])
    if a.archive:
        prior = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        logs,program = prior["logs"],prior["executable"]
        observed = read(a.archive/"observed.bin",1<<20)
    else:
        observed,program = bank.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),harness,b"")
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    check(expected == observed,"wrong native helper observation")
    audited = base.dispatch_audit.verified(files,logs)
    check(audited == 41,"incomplete proofs")
    data = {name+".lean":text.encode() for name,text in files.items()}
    data.update({"positions.json":canonical(positions),"choices.json":canonical(choices),
                 "deterministic.json":canonical(fixed),"observed.bin":observed,
                 "helpers.c":harness,"rules.json":canonical(rules),
                 "projection.json":canonical([orders,enum,imm])})
    report = dict(model=abi.dec.MODEL,operands=base.REPORT,signatures=abi.REPORT,
                  dimensions=dims.REPORT,bindings=abi.dec.REPORT,features=bank.FEATURES,
                  object=bank.OBJECT,executable=program,runtime=digest(canonical(runtime)),
                  bodies=digest(canonical([sail,c])),counts=counts,
                  decoders=len(decoders),calls=len({(k,i) for k,i,_ in positions}),
                  deterministic=len(fixed),choices=len(choices),positions=len(positions),
                  rules=len(set(rules)),controls=edits,changed_trees=len(rows),
                  statements=dict(sail=visits[0],c=visits[1]),
                  observations=len(observed)//8,proof_checks=audited,logs=logs,
                  files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    sha = digest(data["report.json"])
    check(sha == REPORT,"changed helper report "+sha)
    if a.archive:
        check({p.name for p in a.archive.iterdir()} == data.keys(),"unexpected archive entries")
        for k,v in data.items():
            check(read(a.archive/k,2<<20) == v,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
    print("Checked 372 helper positions (270 deterministic, 102 choice),"
          " 34353 observations, 402 mutations and 41 proof dependencies.",sha)


if __name__ == "__main__":
    main()
