"""Check paths through the count, saturation and data movement primitives."""
import re

import execution_helpers_paths as language
from execution_dimensions import check

WIDTHS = (8,16,32,64)
LENGTHS = (128,256,512,1024,2048)
SHARED = ("DecodePredCount","SatQ","SignedSatQ","UnsignedSatQ","asl_Int","Extend","Elem_read","PredTest")
DEVICE = ("X_read","X_set","Z_read","Z_set","P_set","Elem_set")
EXTRA = ("FirstActive","LastActive","NoneActive","ActivePredicateElement","PredicateElement","FloorPow2")


def sources(text,model,index):
    def find(k):
        result, = re.findall(r"^function "+k+r" [^=\n]+ = \{.*?^}",text,re.M|re.S)
        return result
    sail = {k:find(k) for k in SHARED+DEVICE+EXTRA}
    c = {k:model[index["z"+k]].decode() for k in sail}
    check("function ConstrainUnpredictableBool which = {\n    return(__UNKNOWN_boolean())\n}" in text
          and "function __UNKNOWN_boolean() : unit -> bool = undefined" in text,"upper policy")
    return sail,c


def registers(sail):
    def same(k,s):
        check(sail[k].split()==("function "+k+" "+s).split(),"different Sail "+k)
    same("X_read","""(n, width) = {
        assert(n >= 0 & n <= 31);
        assert(width == 8 | width == 16 | width == 32 | width == 64);
        if n != 31 then { return(_R(n)[width - 1 .. 0]) } else { return(Zeros(width)) }
    }""")
    same("X_set","""(n, width, value_name) = {
        assert(n >= 0 & n <= 31); assert(width == 32 | width == 64);
        if n != 31 then { _R(n) = ZeroExtend(value_name, 64) }; return()
    }""")
    same("Z_read","""(n, width) = {
        let 'VL = CurrentVL_read();
        assert(n >= 0 & n <= 31); assert(width == VL); return(_Z[n][width - 1 .. 0])
    }""")
    for letter,bound,full in (("P","DIV(VL, 8)","MAX_PL"),("Z","VL","MAX_VL")):
        extra = "assert(constraint((0 <= 'n & 'n < 16)));" if letter == "P" else ""
        same(letter+"_set","""(n, width, value_name) = {
            let 'VL = CurrentVL_read(); assert(n >= 0 & n <= 31);
            assert(width == BOUND);
            if ConstrainUnpredictableBool(Unpredictable_SVEZEROUPPER) then {
                EXTRA _REG[n] = ZeroExtend(value_name, FULL)
            } else { EXTRA _REG[n][width - 1 .. 0] = value_name }
        }""".replace("BOUND",bound).replace("EXTRA",extra).replace("FULL",full).replace("_REG","_"+letter))
    same("Elem_set","""(vector_name__arg, e, size, value_name) = {
        vector_name : bits('N) = vector_name__arg;
        assert(e >= 0 & (e + 1) * size <= 'N);
        vector_name[(e + 1) * size - 1 .. e * size] = value_name;
        return(vector_name)
    }""")


class Machine(language.Machine):
    vl = 128
    region = 0
    write = None

    def compiled(self,p,env):
        if not any(p is self.bodies[k] for k in (*EXTRA[:3],"FloorPow2")):
            return super().compiled(p,env)
        pc = 0
        for _ in range(20000):
            if pc == len(p.code):
                check(p.out and env[p.out] is not None,"no result")
                return env[p.out]
            self.count += 1
            op,*xs = p.code[pc]
            pc += 1
            if op=="declare":
                env[xs[0]] = None
            elif op=="assign":
                env[xs[0]] = self.eval(xs[1],env)
            elif op=="eval":
                self.eval(xs[0],env)
            elif op=="test":
                if not self.test(self.eval(xs[0],env)):
                    pc = xs[1]
            elif op=="jump":
                pc = xs[0]
            elif op=="return":
                check(p.out is None,"unexpected result")
                return self.eval(xs[0],env)
            else:
                raise ValueError("unexpected control "+op)
        raise ValueError("loop limit")

    def source(self,code,env):
        if "vector_name" in env:
            env["N"] = len(env["vector_name"])
        if "x" in env and isinstance(env["x"],tuple):
            env["M"] = len(env["x"])
        return super().source(code,env)

    def compare(self,high,x,y):
        if x == "integer":
            self.queries.append((high,y))
            return self.region == (1 if high else -1)
        return x>y if high else x<y

    def eval(self,node,env):
        op,*a = node
        if op == "var" and a[0] in ("z_Z","z_P"):
            return a[0]
        if op in ("+","<",">","<="):
            x,y = (self.eval(b,env) for b in a)
            if op in ("<",">"):
                return self.compare(op==">",x,y)
            return x+y if op=="+" else x<=y
        if op == "slice":
            x,h,l = (self.eval(b,env) for b in a)
            if x == "integer" or type(x) is int:
                return "low",x,h,l
            return x[l:h+1]
        if op == "call" and a[0]=="vector_update_zz5vecz8z5bvz9":
            check(a[1][0][0]=="ref" and a[1][1]==("var",a[1][0][1]),"different destination")
        return super().eval(node,env)

    def primitive(self,k,a):
        if k in ("CurrentVL_read","zCurrentVL_read"):
            return self.vl
        if k == "zFloorPow2":
            return self.invoke("FloorPow2",*a)
        if k == "FloorPow2":
            v, = a
            check(v > 0 and v & (v-1)==0,"not a power of two")
            return v
        if k in ("DIV","ediv_int","zfdiv_int"):
            x,y = a
            check(y>0 and x%y == 0,"unexpected division")
            return x//y
        if k == "zfmod_int":
            return a[0]%a[1]
        if k in ("z__id","__id"):
            x, = a
            return x
        if k == "add_int":
            return a[0]+a[1]
        if k == "gteq":
            return a[0]>=a[1]
        if k == "lteq":
            return a[0]<=a[1]
        if k in ("gt","lt"):
            return self.compare(k=="gt",*a)
        if k == "zneq_int":
            return a[0]!=a[1]
        if k in ("negate","neg_int"):
            return -a[0]
        if k == "pow2":
            return 1<<a[0]
        if k == "zinteger_subrange":
            return ("low",*a)
        if k in ("SInt","sail_signed","UInt","sail_unsigned"):
            return ("signed" if k in ("SInt","sail_signed") else "unsigned",a[0])
        if k in ("SignExtend","sign_extend"):
            x,n = a
            return x+(x[-1],)*(n-len(x))
        if k == "vector_subrange_lbits":
            x,h,l = a
            check(0<=l<=h<len(x),"bad read")
            return x[l:h+1]
        if k == "vector_update_subrange_lbits":
            x,h,l,y = a
            check(0<=l<=h<len(x) and h-l+1==len(y),"bad write")
            return x[:l]+y+x[h+1:]
        if k in ("zget_R","vector_access_zz5vecz8z5bvz9"):
            bank,n = ("X",a[0]) if k=="zget_R" else a
            check(n == self.slot and bank==self.bank,"wrong read")
            return self.before
        if k in ("zset_R","vector_update_zz5vecz8z5bvz9"):
            check(self.write is None,"second write")
            self.write = ("X",*a) if k=="zset_R" else tuple(a)
            return ()
        if k in ("CONVERT_OF:lbits:sbits","CONVERT_OF:sbits:fbits"):
            check(a[-1] is True,"bit direction")
            return a[0]
        if k in EXTRA[:3]:
            mask,x,w = a
            seen = [i for i in range(0,len(mask),w//8) if mask[i]]
            if k=="NoneActive":
                return (int(not any(x[i] for i in seen)),)
            return (x[seen[-1 if k=="LastActive" else 0]] if seen else 0,)
        return super().primitive(k,a)


def make(sail,c):
    s,w = {},{}
    for k in SHARED:
        raw = sail[k].replace("2 ^ (N - 1)","pow2(N - 1)")
        s[k] = language.parse(raw,k,False)
    for k in SHARED+DEVICE+EXTRA:
        raw = c[k]
        if k=="FloorPow2":
            check("for_start_" not in raw,"loop label collision")
            raw = raw.replace("while_","for_start_")
        w[k] = language.parse(raw,k,True)
    return Machine(False,s),Machine(True,w)


def counts(s,c):
    banks = []
    for vl in LENGTHS:
        s.vl = c.vl = vl
        for width in WIDTHS:
            rows = []
            for p in range(32):
                a = s.invoke("DecodePredCount",language.const(p,5),width)
                b = c.invoke("DecodePredCount",language.const(p,64),width)
                check(type(a) is int and a==b and 0<=a<=vl//width,"wrong count")
                rows.append([a,b])
            banks.append([vl,width,rows])
    return banks


def saturation(s,c):
    for width in WIDTHS[1:]:
        for unsigned in (True,False):
            lo = 0 if unsigned else -2**(width-1)
            hi = (2**width if unsigned else 2**(width-1))-1
            x = tuple(range(2,width+2))
            for m in (s,c):
                check(m.invoke("asl_Int",x,unsigned)==("unsigned" if unsigned else "signed",x),
                      "wrong integer interpretation")
                check(m.invoke("Extend",x,64,unsigned)==x+((0 if unsigned else x[-1]),)*(64-width),
                      "wrong widening")
                for region,value in ((1,hi),(-1,lo),(0,"integer")):
                    m.region,m.queries = region,[]
                    got = m.invoke("SatQ","integer",width,unsigned)
                    expected = [(True,hi)]+([] if region==1 else [(False,lo)])
                    check(m.queries==expected and got==(("low",value,width-1,0),region!=0),
                          "saturation path")


def lanes(s,c):
    counter = 0
    for vl in LENGTHS:
        for esize in WIDTHS:
            for total,width in ((vl,esize),(vl//8,esize//8)):
                before = tuple(range(total))
                value = tuple(range(total,total+width))
                for i in range(total//width):
                    lo,hi = i*width,(i+1)*width
                    if total == vl:
                        for m in (s,c):
                            check(m.invoke("Elem_read",before,i,width)==before[lo:hi],"different lane")
                    got = c.invoke("Elem_set",before,i,width,value)
                    check(got==before[:lo]+value+before[hi:],"different lane assignment")
                    counter += 1
    return counter


def moves(c):
    for n in range(32):
        c.slot,c.bank,c.write = n,"X",None
        c.before = tuple(range(2,66))
        for width in (32,64):
            check(c.invoke("X_read",n,width) == (c.before[:width] if n<31 else (0,)*width),
                  "X read or zero register")
        value = tuple(range(66,130))
        check(c.invoke("X_set",n,64,value) == () and
              c.write == (("X",n,value) if n<31 else None),"X transfer")
    for vl in LENGTHS:
        c.vl = vl
        for reg,width,physical,slots in (("Z",vl,2048,32),("P",vl//8,256,16)):
            c.bank = "z_"+reg
            c.before = tuple(range(physical))
            value = tuple(range(physical,physical+width))
            for n in range(slots):
                c.slot,c.write = n,None
                if reg=="Z":
                    check(c.invoke("Z_read",n,width)==c.before[:width],"Z read")
                check(c.invoke(reg+"_set",n,width,value)==() and
                      c.write==(c.bank,n,value+c.before[width:]),"P or Z transfer")


def scans(sail):
    def require(k,s):
        check(sail[k].split()==("function "+k+" "+s).split(),"different Sail "+k)
    require("FloorPow2","""x = {
        assert(x >= 0);
        n : {'n, 'n > 0. int('n)} = 1;
        if x == 0 then { return(0) };
        while x >= pow2(n) do { n = n + 1 };
        let 'n = n;
        let r = 2 ^ (n - 1); assert(r >= 0); return(r)
    }""")
    prefix = """(pred, e, esize) = {
        assert(esize == 8 | esize == 16 | esize == 32 | esize == 64 | esize == 128);
        let 'n = e * DIV(esize, 8); assert(n >= 0 & n < 'N);"""
    require("ActivePredicateElement",prefix+" return([pred[n]] == 0b1) }")
    require("PredicateElement",prefix+" return([pred[n]]) }")
    for k in EXTRA[:3]:
        direction = "(elements - 1) to 0 by 1 in dec" if k=="LastActive" else "0 to (elements - 1) by 1 in inc"
        test = "ActivePredicateElement(mask, e, esize)"
        found,last = "PredicateElement(x, e, esize)","0b0"
        if k == "NoneActive":
            test += " & ActivePredicateElement(x, e, esize)"
            found,last = "0b0","0b1"
        require(k, """(mask, x, esize) = {
            let 'elements = DIV('N, DIV(esize, 8));
            foreach (e from DIRECTION) {
                if TEST then { return(FOUND) }; ()
            };
            return(LAST)
        }""".replace("DIRECTION",direction).replace("TEST",test).replace("FOUND",found).replace("LAST",last))


def flags(s,c,banks):
    runs = 0
    for vl,w,table in banks:
        for n in sorted(set(a for a,_ in table)):
            x = tuple(int(i % (w//8)==0 and i//(w//8)<n) for i in range(vl//8))
            a = s.invoke("PredTest",x,x,w)
            b = c.invoke("PredTest",x,x,w)
            check(language.unsigned(a)==language.unsigned(b)==(8 if n else 6),"predicate flags")
            runs += 1
    return runs


def check_all(sail,c):
    registers(sail)
    scans(sail)
    a,b = make(sail,c)
    banks = counts(a,b)
    saturation(a,b)
    lanes_checked = lanes(a,b)
    moves(b)
    flag_checks = flags(a,b,banks)
    return banks,dict(lanes=lanes_checked,flags=flag_checks,sail=a.count,c=b.count)
