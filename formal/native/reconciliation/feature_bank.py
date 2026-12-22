"""Check the repaired Arm feature bank and connect it to the A64 flag words."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

import execution_dimensions as dimensions
import flag_effects as flag
import translation_registers as tr

HERE = Path(__file__).resolve().parent
check, read, digest, gen = flag.check, flag.read, flag.digest, flag.gen
match = flag.edges.census.correspond
PIN = "730e40e3326a5a761a279d85f5c6cf0c6233cf68d940458c1f6120034071bde4"
V = "zz5vecz8z5boolz9"
LENGTH = """int64_t zCurrentVL_read(unit zgsz31) {
    __label__ case_1,finish_match_2,end_function_3,end_block_exception_4;
    int64_t zcbz31; int64_t zgaz31; zgaz31=zCurrentSVL_read(UNIT);
    int64_t zgsz32;
    { __label__ cleanup_5,end_cleanup_6;
      int64_t zSVL; zSVL=zgaz31;
      int64_t zgaz35;
      { bool zgaz34;
        { bool zgaz33; zgaz33=zHaveSME(UNIT);
          bool zgsz33;
          if (zgaz33) {
             uint64_t zgaz32; zgaz32=zPSTATE.zSM; zgsz33=(zgaz32==UINT64_C(0b1));
          } else { zgsz33=false; }
          zgaz34=zgsz33;
        }
        if (zgaz34) { zgaz35=zSVL; } else { zgaz35=zCurrentNSVL_read(UNIT); }
      }
      zcbz31=zgaz35;goto cleanup_5;goto finish_match_2;goto end_cleanup_6;
      cleanup_5:; goto end_function_3;end_cleanup_6:;
    }
    case_1:;sail_match_failure("CurrentVL_read");
    finish_match_2:; zcbz31=zgsz32;
    end_function_3:; return zcbz31;
    end_block_exception_4:; return INT64_C(0xdeadc0de);
}"""
STORE = """static void vector_update_zz5vecz8z5boolz9(zz5vecz8z5boolz9 *rop,
             zz5vecz8z5boolz9 op, sail_int n, bool elem) {
  int m = sail_int_get_ui(n);
  if (rop->data == op.data) { rop->data[m] = elem; }
  else { COPY(zz5vecz8z5boolz9)(rop, op); rop->data[m] = elem; }
}"""
ALLOC = """static void undefined_vector_zz5vecz8z5boolz9(zz5vecz8z5boolz9 *rop,
             sail_int len, bool elem) {
  rop->len = sail_int_get_ui(len);
  rop->data = sail_new_array(bool, rop->len);
  for (int i=0; i<(rop->len); i++) { (rop->data)[i] = elem; }
}"""


def source(text):
    raw = re.findall(r"^enum Feature = \{\n([^}]+)^}",text,re.M)
    check(len(raw) == 1,"feature declaration")
    names = re.findall(r"FEAT_\w+",raw[0])
    check(len(set(names)) == len(names) == 258 and
          raw[0] == "  "+",\n  ".join(names)+"\n","feature ordering")
    reg = re.findall(r"^register (FEAT_\w+)_IMPLEMENTED : bool = (true|false)$",text,re.M)
    check([k for k,_ in reg] == names,"register ordering")
    def assignment(k,v):
        return "FeatureImpl[num_of_Feature("+k+")] = "+v+";"
    init = "function InitFeatureImpl () = {\n"
    init += "".join("    "+assignment(k,k+"_IMPLEMENTED")+"\n" for k in names)
    init += "    return()\n}"
    clear = "\n".join("        "+assignment(k,"false") for k in names[4:8])
    check(names[4:8] == ["FEAT_AA64EL"+str(i) for i in range(4)],"wrong reset slice")
    check(text.count("register FeatureImpl : vector(259, bool)\n") == 1 and
          flag.first("InitFeatureImpl",text) == init and text.count(clear) == 1 and
          flag.first("IsFeatureImplemented",text) ==
          "function IsFeatureImplemented feat = {\n    return(FeatureImpl[num_of_Feature(feat)])\n}"
          and len(re.findall(r"\bFeatureImpl\b",text)) == 264, "feature program")
    hits = re.findall(r"^function (\w+) \(\) = \{\n    return\(IsFeatureImplemented\((FEAT_\w+)\)\)\n}",
                      text,re.M)
    check(len(hits) == len(dict(hits)) == 168 and len({y for _,y in hits}) == 158,
          "different feature wrappers")
    return names,dict(reg),{k:names.index(v) for k,v in hits}


def stores(rows):
    return "".join(f"""
        {{ {{
          RECREATE(sail_int)(&zghz3{i});
          CONVERT_OF(sail_int,mach_int)(&zghz3{i},INT64_C({i}));
          vector_update_{V}(&zFeatureImpl,zFeatureImpl,zghz3{i},{v});
        }} unit zgsz3{i+1}; zgsz3{i+1}=UNIT; }}
        """ for i,v in rows)


def init_body(names):
    return ("""unit zInitFeatureImpl(unit zgsz30) {
      __label__ cleanup_1,end_cleanup_1,end_function_1,end_block_exception_1;
      unit zcbz31;""" + stores((i,"z"+k+"_IMPLEMENTED") for i,k in enumerate(names))
            + "zcbz31=UNIT;" + tr.CLEAN +
            "return zcbz31; end_block_exception_1:; return UNIT; }")


def wrapper(k,feature):
    return ("bool z"+k+"""(unit zgsz31) {
      __label__ cleanup_1,end_cleanup_1,end_function_1,end_block_exception_1;
      bool zcbz31; zcbz31=zIsFeatureImplemented(z"""+feature+");"+tr.CLEAN+
            "return zcbz31; end_block_exception_1:; return false; }")


def check_bodies(text, model):
    names,reg,wrappers = source(text)
    check(names[233] == "FEAT_SME" and flag.first("CurrentVL_read",text) ==
          """function CurrentVL_read () = {
    let 'SVL = CurrentSVL_read();
    return(if HaveSME() & PSTATE.SM == 0b1 then SVL else CurrentNSVL_read())
}""","wrong length sources")
    templates = dict(zCurrentVL_read=LENGTH,zInitFeatureImpl=init_body(names),znum_of_Feature=tr.ordinal(names),
                     zIsFeatureImplemented=tr.LOOKUP)
    enum = "enum zFeature { "+", ".join("z"+k for k in names)+" };"
    check(model.count(enum.encode()) == 1, "C feature enum")
    initial = re.findall(rb"^  z(FEAT_\w+)_IMPLEMENTED = (true|false);$",model,re.M)
    check([(x.decode(),y.decode()) for x,y in initial] == list(reg.items()), "feature defaults")
    check(re.findall(rb"^bool z(FEAT_\w+)_IMPLEMENTED;$",model,re.M) ==
          [k.encode() for k in names],"feature types")
    templates.update({"z"+k:wrapper(k,names[i]) for k,i in wrappers.items()})
    intervals = flag.edges.census.index(model)
    bodies = {k:model[intervals[k]] for k in templates}
    for k in ("storage type","storage"):
        check(model.count(tr.auxiliary()[k].encode()) == 1,"missing "+k)
    for k,s in (("vector_access_",tr.auxiliary()["vector"]),("vector_update_",STORE),
                ("undefined_vector_",ALLOC)):
        i = model.index(b" "+(k+V).encode()+b"(")
        templates[k] = s
        bodies[k] = model[model.rindex(b"\n",0,i)+1:model.index(b"\n}\n",i)+2]
    after = model.index(b", false);",model.index(b"vector_update_"+V.encode()+b"(&zFeatureImpl",
                        intervals["zIsFeatureImplemented"].stop))
    begin = model.rindex(b"\n      {\n        {\n",0,after)
    finish = model.index(b"\n      {\n        unit ",after)
    templates["clear"] = stores((i,"false") for i in range(4,8))
    bodies["clear"] = model[begin:finish]
    site = model.index(b"UNDEFINED(vector_zz5vecz8z5boolz9)(&zFeatureImpl,")
    bodies["allocate"] = model[model.rindex(b"RECREATE(",0,site):model.index(b";",site)+1]
    templates["allocate"] = """RECREATE(sail_int)(&zghz31);
        CONVERT_OF(sail_int,mach_int)(&zghz31,INT64_C(259));
        UNDEFINED(vector_zz5vecz8z5boolz9)(&zFeatureImpl,zghz31,false);"""
    check(all(model.count((call+"("+V+")(&zFeatureImpl);").encode()) == 1
              for call in ("CREATE","KILL")) and model.count(b"zFeatureImpl") == 529,
          "feature access census")
    for k,s in templates.items():
        match(s.encode(),bodies[k])
    scratch = re.findall(rb"RECREATE\(sail_int\)\(&(\w+)\);",bodies["zInitFeatureImpl"])
    check(len(set(scratch)) == len(scratch) == 258,"wrong scratch cells")
    for entry,op,order in (("startup_","CREATE",reversed(scratch)),("finish_","KILL",scratch)):
        key = entry+"zInitFeatureImpl"
        raw = flag.definition(model,key)
        code = "void "+key+"(void){"
        code += "".join(op+"(sail_int)(&"+k.decode()+");" for k in order)
        code += "}"
        check(list(flag.edges.census.lex(code.encode())) == list(flag.edges.census.lex(raw)),
              "scratch mismatch")
        bodies[key] = raw
    lookup, = re.findall(rb"RECREATE\(sail_int\)\(&(\w+)\);",bodies["zIsFeatureImplemented"])
    slots = set(scratch+[lookup])
    check(len(slots) == 259, "overlapping lookup scratch")
    counts = Counter(re.findall(rb"zghz3\d+",model))
    declarations = set(re.findall(rb"^sail_int (zghz3\d+);$",model,re.M))
    check(slots <= declarations and all(counts[k] == 6 for k in slots),"scratch uses")
    for entry,op in (("startup_","CREATE"),("finish_","KILL")):
        k = entry+"zIsFeatureImplemented"
        begin = model.index(("void "+k+"(void)").encode())
        bodies[k] = model[begin:model.index(b"\n}\n",begin)+2]
        spec = "void "+k+"(void){"+op+"(sail_int)(&"+lookup.decode()+");}"
        check(list(flag.edges.census.lex(spec.encode())) == list(flag.edges.census.lex(bodies[k])),
              "lookup scratch")
    return names,reg,wrappers,templates,bodies



def config(names,wrappers):
    lines = ["import FeatureBank","import FlagWrite","namespace NiuePay.FeatureBank",
             "open NiuePay.FlagWrite","set_option maxRecDepth 8192",
             "def aliases : List (String × Feature) := ["]
    lines.append(",\n".join(f'    ("{k}", ⟨{i}, by decide⟩)' for k,i in sorted(wrappers.items()))+"]")
    lines.extend(["theorem inventory : aliases.length = 168 := by rfl",
                  "#print axioms inventory", ""])
    for key in ("Manipulate","Format"):
        alias = "HaveFlag"+key+"Ext"
        i = wrappers[alias]
        check(names[i] == ("FEAT_FlagM" if key == "Manipulate" else "FEAT_FlagM2"),"changed selector")
        lines += [f"def {alias} : Feature := ⟨{i}, by decide⟩",
            f'theorem has{key} : ("{alias}", {alias}) ∈ aliases := by decide',
            f"#print axioms has{key}"]
    for k,_,_,which,tag,_ in flag.OPS:
        alias = "HaveFlag"+which+"Ext"
        i = wrappers[alias]
        check(names[i] == "FEAT_"+tag, "wrong flag query")
        args = "q false" if tag == "FlagM" else "false q"
        lines += [f"def from_{k} (emit : Bool) (a r : Bank) (clear n z c v : Bool) :",
             "    Option (Bool × Quad (BitVec 64)) := do",
             f"  let q ← if emit then (program a r clear).bind (fun t => get t {alias})",
             f"          else some (sail a r clear {i})",
             f"  outcome_{k} emit {args} n z c v",
             f"theorem bank_{k} (emit : Bool) (a r : Bank) (clear n z c v : Bool) :",
             f"    from_{k} emit a r clear n z c v = some (if r {i} then",
             f"      (false, lift (sail_{k} n z c v)) else (true, lift (n,z,c,v))) := by",
             f"  unfold from_{k}",
             "  rw [query]",
             f"  have yes : {i} < 258 := by decide",
             f"  have no : ¬ {i} ≤ 7 := by decide",
             f"  simp only [{alias}, sail, yes, no, and_false, ↓reduceIte, ite_self,",
             f"    Option.bind_eq_bind,Option.bind_some,whole_{k}]",
             f"#print axioms bank_{k}", ""]
    return "\n".join(lines+["end NiuePay.FeatureBank",""])


def controls(names, wrappers, templates, bodies):
    negatives = Counter()
    def reject(k,old,new,group):
        raw = bodies[k]
        check(old != new and raw.count(old) == 1,"bad edit "+k)
        try:
            match(templates[k].encode(),raw.replace(old,new))
        except ValueError:
            negatives[group] += 1
            return
        raise ValueError("accepted edit "+k)
    for i,k in enumerate(names):
        lhs = b"INT64_C(%d)" % i
        rhs = b"INT64_C(%d)" % ((i+1)%258)
        reject("znum_of_Feature",lhs,rhs,"ordinal")
        reject("zInitFeatureImpl",lhs,rhs,"index")
        def reg(j):
            return ("z"+names[j]+"_IMPLEMENTED);").encode()
        reject("zInitFeatureImpl",reg(i),reg((i+1)%258),"register")
    for k,i in wrappers.items():
        reject("z"+k,("z"+names[i]).encode(),("z"+names[(i+1)%258]).encode(),"wrapper")
    for i in range(4,8):
        reject("clear",b"INT64_C(%d)" % i,b"INT64_C(8)","clear")
    reject("vector_update_",b"==",b"!=","alias")
    reject("vector_access_",b"[m]",b"[m+1]","read")
    reject("undefined_vector_",b"i++",b"i--","stride")
    reject("allocate",b"INT64_C(259)",b"INT64_C(258)","length")
    for old,new in ((b"zHaveSME(",b"zHaveSME2("),(b"zCurrentSVL_read(",b"zCurrentNSVL_read("),
                    (b"zPSTATE.zSM",b"zPSTATE.zT"),(b"0b1",b"0b0"),
                    (b"zCurrentNSVL_read(",b"zCurrentSVL_read(")):
        reject("zCurrentVL_read",old,new,"length-selection")
    return dict(negatives)



def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--arm",type=Path,required=True)
    p.add_argument("--flags",type=Path,required=True)
    p.add_argument("--dimensions",type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--checked",type=Path,help="use trusted local parent objects")
    a = p.parse_args()
    root = a.packet/"inputs/new/arm-v9.4-a"
    text = "\n".join(read(root/k,12<<20,h).decode() for k,h in gen.pin.arm(root,"new")[0]["inputs"])
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,flag.barrier.MODELS[0])
    names,reg,wrappers,templates,bodies = check_bodies(text,model)
    negatives = controls(names,wrappers,templates,bodies)
    check(sum(negatives.values()) == 955,"missing negative control")
    result = json.loads(read(a.flags/"report.json",1<<20,flag.PIN))
    generated,parts = flag.code(a.packet,model)
    flags = dict(FlagRetry=(HERE/"FlagRetry.lean").read_text(),FlagWrite=generated)
    check(result["definitions"] == parts and result["modules"] ==
          {k:digest(s.encode()) for k,s in flags.items()} and
          all(read(a.flags/(k+".lean"),1<<20) == s.encode() for k,s in flags.items()),
          "flag input changed")
    dim,raw = dimensions.pinned(a.dimensions,dimensions.REPORT)
    check(dim["model"] == result["model"],"wrong dimension build")
    deps = {k:raw[k+".lean"].decode() for k in ("ExecutionOperands","ExecutionDimensions","DimensionRows")}
    check(dim["logs"].keys() == deps.keys(), "unexpected dimension logs")
    files = dict(FeatureBank=(HERE/"FeatureBank.lean").read_text(),
                 FeatureConfig=config(names,wrappers),
                 FeatureDimensions=(HERE/"FeatureDimensions.lean").read_text())
    if a.archive:
        check(not (a.checked or a.lean_bin),"unexpected proof arguments")
        report = json.loads(read(a.archive/"report.json",1<<20,PIN))
        for k,s in files.items():
            check(read(a.archive/(k+".lean"),1<<20) == s.encode(),"different feature proof "+k)
        logs = report["logs"]
    else:
        check(a.lean_bin,"provide --lean-bin")
        parent,prior = flag.parents(a.packet,a.arm)
        logs = flag.build(a.lean_bin.resolve(),a.checked,parent,prior,flags|deps|files)
        for k,s in (result["logs"]|dim["logs"]).items():
            check(s == logs.pop(k),"parent build changed "+k)
    count = flag.edges.audit.verified(files,logs)
    check(count == 21 and len(bodies) == 181,"unexpected coverage")
    fresh = dict(parent=flag.PIN,dimensions=dimensions.REPORT,model=flag.barrier.MODELS[0],features=names,
                 initial=reg,wrappers=wrappers,controls=negatives,logs=logs,conclusions=count,
                 modules={k:digest(s.encode()) for k,s in files.items()},
                 fragments={k:digest(raw) for k,raw in bodies.items()})
    if a.archive:
        check(fresh == report,"changed feature records")
        print("Matched 258 feature slots, 168 wrappers, 21 proof checks and 955 edits offline.")
    else:
        a.out.mkdir()
        for k,s in files.items():
            (a.out/(k+".lean")).write_text(s)
        gen.write(a.out/"report.json",fresh)
        print(count,gen.file_sha(a.out/"report.json"))


if __name__ == "__main__":
    main()
