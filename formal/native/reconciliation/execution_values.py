"""Select the exact field, comparison and constant cases for ExecutionOperands."""
from collections import Counter
from hashlib import sha256
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import execution_provenance as operand
import regenerated_tokens as release

abi,check,encode = operand.abi,operand.check,operand.encode
HERE = Path(__file__).resolve().parent
C_HASH = "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52"
H_HASH = "59fe021abb80ec89b166001569e13f00fee5d5db0619f028ce946b5520144b46"


def runtime(packet):
    """Check the exact release, helper implementations and Sail external maps."""
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        release.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        source = abi.source.pin.read(lib/"sail.c",2 << 20,C_HASH).decode()
        header = abi.source.pin.read(lib/"sail.h",2 << 20,H_HASH).decode()
    for line in ("typedef int64_t mach_int;","typedef mpz_t sail_int;","typedef uint64_t fbits;"):
        check(line in header,"runtime carrier")
    functions = {}
    for name in ("safe_rshift","CONVERT_OF(lbits, fbits)","sail_unsigned","sail_signed",
                 "CONVERT_OF(mach_int, sail_int)","CONVERT_OF(sail_int, mach_int)",
                 "shl_int","shl_mach_int","add_int"):
        m = re.findall(r"^\w+ "+re.escape(name)+r"\([^\n]+\)\n\{\n.*?^}",source,re.M|re.S)
        check(len(m) == 1,"runtime definition "+name)
        functions[name] = m[0]
    root = packet/"inputs/new/arm-v9.4-a"
    hashes = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    prelude = abi.source.pin.read(root/"src/prelude.sail",12 << 20,hashes["src/prelude.sail"]).decode()
    for op,cname,lean in (("SInt","sail_signed","toInt"),("UInt","sail_unsigned","toNat")):
        blocks = re.findall(r"^val "+op+r"0 = pure \{\n.*?^\} : [^\n]+$",prelude,re.M|re.S)
        check(len(blocks) == 1 and f'c: "{cname}"' in blocks[0] and
              f'lean: "BitVec.{lean}"' in blocks[0] and
              f"overload {op} = "+"{"+op+"0, "+op+"1}" in prelude,"Sail numeric external")
        functions[op] = blocks[0]
    return dict(source=C_HASH,header=H_HASH,prelude=hashes["src/prelude.sail"],functions=functions)


def numeric_conversion(c,temporary,point):
    narrow = operand.unique_write(c,temporary,point,"=")
    m = re.fullmatch(r"CONVERT_OF\(mach_int, sail_int\)\((zghz3\d+)\)",narrow.operands)
    check(m,"expected signed narrowing")
    result = c.require_before(m[1],narrow.line)
    check(len(result) == 1 and result[0].operation in ("sail_unsigned","sail_signed"),
          "wrong integer conversion")
    convert = result[0]
    bits = operand.unique_write(c,convert.operands,convert.line,"CONVERT_OF(lbits, fbits)")
    width = re.fullmatch(r"(z\w+), UINT64_C\((\d+)\) , true",bits.operands)
    check(width and c.refresh[convert.operands] == [(bits.line-1,"lbits")]
          and c.refresh[m[1]] == [(convert.line-1,"sail_int")],"bad bit producer")
    check([typ for _,typ in c.declared[temporary]] == ["int64_t"],"numeric local")
    return convert.operation.removeprefix("sail_"),width[1],int(width[2]),bits.line


def integer_path(c,slot,abi_type,call):
    """Read all links of one actual, including a possible conversion back to sail_int."""
    limit = c.calls[call]
    if abi_type == "sail_int":
        widened = operand.unique_write(c,slot,limit,"CONVERT_OF(sail_int, mach_int)")
        limit,slot = widened.line,widened.operands
    else:
        check(abi_type == "int64_t","wrong numeric carrier")
    named = operand.unique_write(c,slot,limit,"=")
    check(c.declared[slot] == [(named.line-1,"int64_t")],"machine local")
    return (slot,*numeric_conversion(c,named.operands,named.line))


def pieces(term,fields,emitted=False):
    """Only decoder entry fields, bit literals and their concatenations."""
    if term[0] == "id":
        name = term[1] if emitted else encode(term[1])
        if name in fields:
            return ("field",*fields[name]),fields[name][1]
    if term[0] == "lit" and term[1].startswith("0b"):
        width = len(term[1])-2
        return ("literal",width,int(term[1],2)),width
    if term[0] == "bits_zero":
        return ("literal",term[1],0),term[1]
    if term[0] == "concat":
        a,l = pieces(term[1],fields,emitted)
        b,r = pieces(term[2],fields,emitted)
        if a and b and l+r <= 32:
            return ("join",a,b),l+r
    return None,0


def part(term,fields):
    if term[0] not in ("slice","bit") or term[1][0] != "id":
        return None
    name = encode(term[1][1])
    if name not in fields:
        return None
    if term[0] == "bit":
        return (*fields[name],term[2],1)
    if term[2][0] == term[3][0] == "lit":
        hi,lo = int(term[2][1]),int(term[3][1])
        return (*fields[name],lo,hi-lo+1)
    return None


def branch(c,fields,site,y,typ,guard):
    selector,relation,source_bits,yes,no = guard.groups()
    name = encode(selector)
    low,width = fields[name]
    if typ == "sail_int":
        widen = operand.unique_write(c,y,site,"CONVERT_OF(sail_int, mach_int)")
        y,site = widen.operands,widen.line
    else:
        check(typ == "int64_t","conditional integer")
    assign = operand.unique_write(c,y,site,"=")
    tmp = assign.operands
    rows = c.require_before(tmp,assign.line)
    check(len(rows) == 2 and rows[0].line == rows[1].line,"missing two-way choice")
    m = re.fullmatch(r"if \((z\w+)\) \{  "+tmp+r" = INT64_C\((\d+)\);  \} else \{  "
                     +tmp+r" = INT64_C\((\d+)\);  \}",c.lines[rows[0].line].strip())
    check(m and (m[2],m[3]) == (yes,no),"different selected literals")
    cond = operand.unique_write(c,m[1],rows[0].line,"=")
    check(cond.operands == f"({name} {relation} UINT64_C({source_bits}))" and
          len(source_bits) == width+2,"different literal guard")
    return ("branch",low,width,relation == "==",int(source_bits,2),int(yes),int(no))


def increment(c,field,width,n,site,y):
    named = operand.unique_write(c,y,site,"=")
    narrowed = operand.unique_write(c,named.operands,named.line,"=")
    m = re.fullmatch(r"CONVERT_OF\(mach_int, sail_int\)\((zghz3\d+)\)",narrowed.operands)
    check(m,"increment narrowing")
    add = operand.unique_write(c,m[1],narrowed.line,"add_int")
    a,b = add.operands.split(", ")
    lhs = operand.unique_write(c,a,add.line,"CONVERT_OF(sail_int, mach_int)")
    rhs = operand.unique_write(c,b,add.line,"CONVERT_OF(sail_int, mach_int)")
    check(numeric_conversion(c,lhs.operands,lhs.line)[:3] == ("unsigned",field,width)
          and rhs.operands == f"INT64_C({n})","different increment")


def atom(sail,c,fields,call,x,y,kind,typ,enums=None):
    if kind == "literal":
        check(y == f"INT64_C({x})" and typ == "int64_t","literal slot")
        return ("integer_literal",int(x))
    if kind not in ("anonymous","name","shadow"):
        return ("other",)
    if y in fields:
        check(encode(x) == y and typ == "uint64_t","unconverted field")
        return ("bits",*fields[y])
    tree = sail.expression(x)
    if tree[0] == "id" and kind == "name":
        name = encode(tree[1])
        if name in fields and typ == "uint64_t":
            check(operand.unique_write(c,y,c.calls[call],"=").operands == name,"field copy")
            return ("bits",*fields[name])
        if typ.startswith("enum z") and enums is not None:
            key = typ[6:].replace("zz","z")
            check("enum "+encode(key) == typ and tree[1] in enums[key] and
                  operand.unique_write(c,y,c.calls[call],"=").operands == name,"enum constructor")
            return ("enumVal",key,enums[key].index(tree[1]))
    if tree[0] == "writes" and len(sail.bindings[x]) == 1:
        m = re.fullmatch(r"if (\w+) (==|!=) (0b[01]+) then (\d+) else (\d+)",sail.bindings[x][0])
        if m and encode(m[1]) in fields:
            return branch(c,fields,c.calls[call],y,typ,m)
    if (tree[0] == "add" and tree[1][0] == "unsigned" and tree[1][1][0] == "id"
            and tree[2][0] == "lit" and tree[2][1].isdigit() and typ == "int64_t"):
        field,n = encode(tree[1][1][1]),int(tree[2][1])
        if field in fields and n <= 64:
            low,width = fields[field]
            increment(c,field,width,n,c.calls[call],y)
            return ("increment",low,width,n)
    if tree[0] == "unsigned" and (p := part(tree[1],fields)):
        _,op,tmp,width,path = integer_path(c,y,typ,call)
        check(op == "unsigned" and width == p[-1] and operand.TEMP.fullmatch(tmp),
              "different subfield conversion")
        operand.match(sail,tree[1],c.tree(tmp,path),(x,))
        return ("partVal",*p)
    if tree[0] in ("eq","ne") and tree[2][0] == "lit" and (p := part(tree[1],fields)):
        row = operand.unique_write(c,y,c.calls[call],"=")
        m = re.fullmatch(r"\((z\w+) (==|!=) UINT64_C\((0b[01]+)\)\)",row.operands)
        check(typ == "bool" and m and m[3] == tree[2][1] and len(m[3]) == p[-1]+2
              and (m[2] == "==") == (tree[0] == "eq"),"different subfield comparison")
        operand.match(sail,tree[1],c.tree(m[1],row.line),(x,))
        return ("partTest",*p,tree[0] == "eq",int(m[3],2))
    if tree[0] in ("signed","unsigned") and tree[1][0] == "id":
        name = encode(tree[1][1])
        if name in fields:
            low,width = fields[name]
            target = integer_path(c,y,typ,call)
            check(target[:4] == (encode(x),tree[0],name,width),"different direct integer source")
            return (tree[0],low,width)
    if tree[0] in ("signed","unsigned") and tree[1][0] == "concat":
        p,width = pieces(tree[1],fields)
        if p:
            result,fn,temp,n,loc = integer_path(c,y,typ,call)
            check((result,fn,n) == (encode(x),tree[0],width)
                  and pieces(c.tree(temp,loc),fields,True) == (p,width),"different joined field")
            return ("joined_"+tree[0],p)
    if (tree[0] == "shl" and tree[1][0] == "lit" and tree[2][0] == "unsigned"
            and tree[2][1][0] == "id" and kind == "name"):
        name = encode(tree[2][1][1])
        base = int(tree[1][1])
        if name in fields and fields[name][1] <= 4 and 0 <= base <= 64:
            low,width = fields[name]
            alias = operand.unique_write(c,y,c.calls[call],"=")
            shift = operand.unique_write(c,alias.operands,alias.line,"=")
            m = re.fullmatch(r"shl_mach_int\(INT64_C\((\d+)\), (z\w+)\)",shift.operands)
            check(typ == "int64_t" and m and int(m[1]) == base and
                  numeric_conversion(c,m[2],shift.line)[:3] == ("unsigned",name,width),
                  "different scaled operand")
            return ("shift",low,width,base)
    if tree[0] in ("eq","ne") and tree[1][0] == "id" and tree[2][0] == "lit":
        name = encode(tree[1][1])
        if name in fields:
            low,width = fields[name]
            literal = tree[2][1]
            op = "==" if tree[0] == "eq" else "!="
            row = operand.unique_write(c,y,c.calls[call],"=")
            check(row.operands == f"({name} {op} UINT64_C({literal}))" and
                  literal.startswith("0b") and len(literal) == width+2 and typ == "bool",
                  "different field comparison")
            return (tree[0],low,width,int(literal,2))
    if tree[0] == "bool" and sail.bindings[x] == [tree[1]]:
        row = operand.unique_write(c,y,c.calls[call],"=")
        check(row.operands == tree[1] and typ == "bool","boolean literal")
        return ("boolVal",tree[1])
    if tree[0] == "lit" and tree[1].isdigit() and sail.bindings[x] == [tree[1]]:
        limit,original = c.calls[call],y
        if typ == "sail_int":
            cast = operand.unique_write(c,y,limit,"CONVERT_OF(sail_int, mach_int)")
            limit,original = cast.line,cast.operands
        else:
            check(typ == "int64_t","integer literal carrier")
        row = operand.unique_write(c,original,limit,"=")
        check(row.operands == f"INT64_C({tree[1]})","integer literal")
        return ("local_literal",int(tree[1]))
    return ("other",)


class Rows:
    def __init__(self,enums=None):
        self.enums = enums
        self.shapes = {}
        self.counts = Counter()
        self.calls = {}
        self.total = self.complete = 0
        self.open_classes = Counter()
        self.examples = {}

    def register(self,key,sail,target,fields,i,record,types):
        xs,ys,kinds = record
        if not xs:
            row = (("unit",),)
        else:
            facts = []
            for x,y,kind,typ in zip(xs,ys,kinds,types,strict=True):
                value = atom(sail,target,fields,i,x,y,kind,typ,self.enums)
                facts.append(value)
                if value[0] == "other":
                    self.open_classes[kind] += 1
                elif value[0] in ("unsigned","signed","eq","ne","local_literal","boolVal",
                                 "joined_signed","joined_unsigned","shift","branch",
                                 "enumVal","partVal","partTest","increment"):
                    self.examples.setdefault(value[0],(sail,target,fields,i,x,y,kind,typ))
            row = tuple(facts)
        self.calls.setdefault(key,[]).append(self.shapes.setdefault(row,len(self.shapes)))
        self.total += 1
        self.complete += int(("other",) not in row)
        self.counts.update(value[0] for value in row)

    def summary(self):
        return dict(positions=self.counts,open_classes=self.open_classes,sites=self.total,
                    shapes=len(self.shapes),complete_sites=self.complete,
                    complete_shapes=sum(("other",) not in row for row in self.shapes))

    def indices(self):
        return dict(rows=list(self.shapes),calls=self.calls,
                    complete=[("other",) not in row for row in self.shapes])


def proof(rows):
    """One entry per distinct ordered call shape. The positional file keeps repetitions."""
    shapes = rows.shapes
    fields = {}
    atoms = {}
    definitions = []
    def tree_name(p):
        if p[0] == "field":
            return "(.field "+fields.setdefault(p[1:],"field"+str(len(fields)))+")"
        if p[0] == "literal":
            return f"(.literal {p[1]} {p[2]} (by decide))"
        check(p[0] == "join","unknown join atom")
        return "(.join "+tree_name(p[1])+" "+tree_name(p[2])+")"

    def atom_name(term):
        if term in atoms:
            return atoms[term]
        op,*parameters = term
        if op.startswith("joined_"):
            value = (".joined "+str(op == "joined_signed").lower()+" "+
                     tree_name(parameters[0])+" (by decide)")
        elif op in ("unsigned","signed","eq","ne","bits","shift","branch","increment",
                    "partVal","partTest"):
            low,width = parameters[:2]
            f = fields.setdefault((low,width),"field"+str(len(fields)))
            if op == "bits":
                value = ".bits "+f
            elif op == "shift":
                value = f".shift {parameters[2]} {f} (by decide) (by decide)"
            elif op == "branch":
                equal,n,y,z = parameters[2:]
                value = f".branch {str(equal).lower()} {f} {n} {y} {z} (by decide) (by decide)"
            elif op == "increment":
                value = f".increment {f} {parameters[2]} (by decide)"
            elif op in ("partVal","partTest"):
                p = f"⟨{f},{parameters[2]},{parameters[3]},by decide,by decide⟩"
                if op == "partVal":
                    value = ".partVal "+p
                else:
                    value = f".partTest {str(parameters[4]).lower()} {p} {parameters[5]}"
            elif op in ("eq","ne"):
                value = ".test "+str(op == "eq").lower()+" "+f+" "+str(parameters[2])
            else:
                value = ".integer "+str(op == "signed").lower()+" "+f
        elif op == "enumVal":
            value = f'.enumVal "{parameters[0]}" {parameters[1]}'
        elif op in ("integer_literal","local_literal"):
            value = ".constant "+str(parameters[0])+" (by decide)"
        elif op == "boolVal":
            value = ".boolVal "+parameters[0]
        else:
            check(op in ("unit","other"),"unknown slot")
            value = "."+op
        ident = "a"+str(len(atoms))
        definitions.append("def "+ident+" : Slot := "+value)
        atoms[term] = ident
        return ident
    lines = ["import ExecutionOperands","","namespace NiuePay.ExecutionOperands.Fixed",
             "set_option autoImplicit false","noncomputable section",""]
    tables = []
    for i,shape in enumerate(shapes):
        check(i == shapes[shape],"unstable shape indexing")
        tables.append("["+",".join(map(atom_name,shape))+"]")
    for (low,width),name in fields.items():
        lines.append(f"def {name} : Field := ⟨{low},{width},by decide,by decide⟩")
    lines.extend([""]+definitions+[""])
    parts = []
    complete = [str(("other",) not in row).lower() for row in shapes]
    for start in range(0,len(tables),64):
        name = "group"+str(len(parts))
        lines.append("def "+name+" : List (List Slot) := [")
        lines.append(",\n".join("  "+x for x in tables[start:start+64])+"]")
        lines.append("theorem "+name+"_closed : "+name+".map noOther = [")
        lines.append("  "+",".join(complete[start:start+64])+"] := by decide")
        lines.append("#print axioms "+name+"_closed")
        parts.append(name)
    lines.extend(["","def rows : List (List Slot) := ["+",".join(parts)+"].flatten",
                  "", "variable {α : Type}", "",
                  "theorem all_calls (i : Fin rows.length) (word : Nat) (s c : Nat → α)",
                  "    (agree : Agreement s c 0 (rows.get i)) :",
                  "    cCall word c 0 (rows.get i) = some (sailCall word s 0 (rows.get i)) :=",
                  "  ordered _ _ _ _ _ agree", "",
                  "theorem complete_call (i : Fin rows.length) (word : Nat) (s c : Nat → α)",
                  "    (complete : noOther (rows.get i) = true) :",
                  "    cCall word c 0 (rows.get i) = some (sailCall word s 0 (rows.get i)) :=",
                  "  closed _ _ _ _ _ ((noOther_iff _).mp complete)","",
                  "#print axioms all_calls","#print axioms complete_call",
                  "","end","end NiuePay.ExecutionOperands.Fixed",""])
    return "\n".join(lines)
