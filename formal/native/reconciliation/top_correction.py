"""Two local, anchor-checked repairs to a private copy of the Sail emission."""
import difflib
import re
from hashlib import sha256

from decode_syntax import require


NAME = "__InstructionExecute"
DERIVED = "dfca2f7acb0fdc5a834a1008ea01697594e09b8db6a576d56fbb6d264025e887"
RETHROW = """  try_154099: ;
    have_exception = true;
  post_exception_handlers_154092: ;"""
THROW_EXIT = """  try_154099: ;
    have_exception = true;
    goto end_block_exception_154104;
  post_exception_handlers_154092: ;"""
FIXED = """        CONVERT_OF(sail_int, mach_int)(&zghz3262547, INT64_C(4));"""
BY_ENCODING = """        if (z__ThisInstrEnc == z__T16) {
          CONVERT_OF(sail_int, mach_int)(&zghz3262547, INT64_C(2));
        } else {
          CONVERT_OF(sail_int, mach_int)(&zghz3262547, INT64_C(4));
        }"""
EDITS = ((RETHROW,THROW_EXIT),(FIXED,BY_ENCODING))


def replace(text,edits=EDITS):
    for original,repaired in edits:
        require(text.count(original)==1, "ambiguous correction")
        text = text.replace(original,repaired)
    return text


def emission(raw,span):
    body = raw[span].decode("ascii")
    fixed = replace(body)
    require(replace(fixed,[(new,old) for old,new in reversed(EDITS)])==body,
            "correction does not round trip")
    derived = b"".join((memoryview(raw)[:span.start],fixed.encode("ascii"),memoryview(raw)[span.stop:]))
    require(sha256(derived).hexdigest()==DERIVED,"unexpected derived emission")
    patch = "".join(difflib.unified_diff(body.splitlines(True),fixed.splitlines(True),
                                         "a/armv9.c","b/armv9.c"))
    before = raw.count(b"\n",0,span.start)
    patch = re.sub(r"^@@ -(\d+),(\d+) \+(\d+),(\d+) @@",
                   lambda m:f"@@ -{before+int(m[1])},{m[2]} +{before+int(m[3])},{m[4]} @@",
                   patch,flags=re.M)
    return derived,patch



def exposed(node):
    if not isinstance(node,tuple) or not node:
        return node
    if node[0]=="unmatched":
        return exposed(node[1])
    if node[0]=="advance" and not node[1]:
        t = exposed(node[2])
        pc = ("add64",("reg","pc"),("lit",2))
        return ("test",("eq",("reg","enc"),("lit",2)),
                ("write","pc",pc,t),("advance",True,t))
    return tuple(exposed(x) for x in node)


def proof(program,trees,procs):
    dag = trees()
    roots = {name:dag.intern(t) for name,t in program.items()}
    lines = ["import TopRepair", "", "namespace NiuePay.TopControl",
             "set_option autoImplicit false", "set_option maxHeartbeats 4000000", "",
             "namespace Edited"]
    for i,node in enumerate(dag.nodes):
        lines.append(f"def n{i} : Tree := {dag.render(node)}")
    lines += ["end Edited","","def corrected : Program"]
    lines += [f"  | .{procs[name]} => Edited.n{idx}" for name,idx in roots.items()]
    lines.append("""
theorem repaired_eq : corrected = exposed sail := by
  funext proc
  cases proc <;> rfl

theorem unrestricted {α : Type} (ext : Handler α) (depth : Nat) :
    run corrected ext depth = run sail ext depth :=
  replacement repaired_eq ext depth

theorem corrected_dispatch {α β : Type}
    (decode : Decode β) (deq : ∀ isa word see, decode true isa word see = decode false isa word see)
    (body : Resume α β) (other : Handler α) (depth : Nat) :
    run corrected (link decode body other true) depth =
      run sail (link decode body other false) depth :=
  linked_replacement repaired_eq decode deq body other depth

namespace Paths
theorem corrected_pending (pc word : Nat) :
    inspect corrected .pending pc word =
      .done pc (-1) (fetch64 pc ++ attempt pc word ++
        [("UsingAArch32",[]),("AArch64_TakePhysicalSErrorException",[1])] ++ cycle false)
        [(-1,0,word,14,10)] := by rfl'

theorem corrected_thumb :
    finalPC (inspect corrected .thumb 4096 0x1234 true) = some 4098 := by rfl
end Paths
end NiuePay.TopControl
""")
    return "\n".join(lines),{"roots":roots,"nodes":dag.nodes}


THEOREMS = ["eval_expose","run_expose","replacement","linked_replacement","repaired_eq",
            "unrestricted","corrected_dispatch","Paths.corrected_pending","Paths.corrected_thumb"]


def validate(derived,spans,c,sail,procs,lower,trees,out,write_json):
    fixed,info={},{}
    for name in procs:
        raw=derived[spans["z"+name]].decode()
        require(raw==(replace(c[name]) if name==NAME else c[name]), "unrelated edit "+name)
        fixed[name],info[name]=lower(name,raw,True)
        require(fixed[name]==exposed(sail[name]),"corrected tree mismatch "+name)
    text,dag=proof(fixed,trees,procs)
    (out/"TopCorrected.lean").write_text(text)
    write_json(out/"corrected-trees.json",dag)
    write_json(out/"corrected-spans.json",info)
    negatives=[]
    for i,edit in enumerate(EDITS):
        partial=lower(NAME,replace(c[NAME],[edit]),True)[0]
        require(partial!=fixed[NAME],"inactive correction")
        negatives.append((["width left at four","unmatched exception still falls through"][i],
                          proof(dict(fixed,**{NAME:partial}),trees,procs)[0]))
    return {"sha256":DERIVED,"size":len(derived),"nodes":len(dag["nodes"]),
            "instructions":sum(r["instructions"] for r in info.values()),
            "visited":sum(r["visited"] for r in info.values())},negatives

