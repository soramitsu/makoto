"""Resolve reads at the assignment or test point on the selected path."""
import execution_writes_paths as paths

ep, check, encode = paths.ep, paths.check, paths.encode
OPS = {"eq","ne","and","or","lt","shl","add","mul","sub","div","zero_extend","sign_extend"}
EXTERNAL = {"fpcr","fpscr","carry","half","one","two","round_mode","rounding","vfp_imm",
            "condition","constraint","shift_tuple","a32_carry","t32_carry","bitmasks"}


def integer(n):
    return ("num",n)


def both(guards):
    g = integer(1)
    for term,truth in reversed(tuple(guards)):
        if not truth:
            term = ("eq",term,integer(0))
        g = term if g==integer(1) else ("and",term,g)
    return g


def width(x):
    if x[0] == "field":
        return x[2]
    if x[0] == "slice":
        return x[2]
    if x[:2] == ("reply","vfp_imm"):
        return x[3][1]
    if x[0] == "bits":
        return x[1]
    if x[0] == "join":
        return x[1]+width(x[2])
    if x[0] == "if":
        check(width(x[2])==width(x[3]),"mixed branch width")
        return width(x[2])
    raise ValueError("unavailable static width "+repr(x)[:64])


class Context:
    def __init__(self,source,c,fields,tags):
        self.sail,self.c = paths.base(source,c,fields)
        self.fields = fields
        self.names = {encode(k):k for k in self.sail.bindings}
        self.tags = tags
        self.tables = {}
        self.prior = {}

    def entries(self,x,y,i):
        key = (x,y)
        if key not in self.tables:
            self.tables[key] = paths.project(self.sail,self.c,x,y,i)
        check(self.tables[key][-1][2]<self.c.calls[i],"late writer")
        return self.tables[key]

    def local(self,key,sl,cl):
        name = self.names[key]
        y = getattr(self.c,"scale",key) if name=="scale" else key
        if name=="scale" and y not in self.c.rows:
            y, = [k for k,v in self.c.rows.items() if len(v)==3 and v[0].operands=="zinit_scale"]
        if name=="imm" and y not in self.c.rows:
            y, = [k for k,v in self.c.rows.items() if len(v)==2 and v[1].operation=="shl_int"
                  and v[1].operands.startswith(k+", ")]
        cache = (key,sl,cl)
        if cache in self.prior:
            return self.prior[cache]
        expr = self.sail.expression(name)
        if name=="imm16" and expr[0]=="writes":
            # A local let shadows the uninitialized outer imm16 at a single use.
            key, = [k for k in self.c.rows if k.startswith("zimm16shadowz3")]
            use = self.c.lines[cl]
            check(use.endswith(" | "+key+";"),"wrong imm16 binding")
            stmt = ep.unique_write(self.c,key,cl,"=")
            actual = self.c.tree(key,cl)
            ep.match(self.sail,expr[2],actual,(name,))
            q,n,_ = self.sail.paths[name][1]
            paths.paired_path(self.sail,self.c,q,self.c.paths[stmt.line])
            check(n<sl and self.c.paths[stmt.line]==self.c.paths[cl],"imm16 scope")
            val = self.value(paths.source_expr(expr[2]),n,stmt.line)
        elif expr[0] != "writes":
            actual = self.c.tree(y,cl)
            ep.match(self.sail,expr,actual,(name,))
            q,n,_ = self.sail.paths[name][0]
            check(n < sl, "late source read")
            lines = self.c.rows[y]
            check(len(lines)==1, "not a single writer")
            statement = lines[0]
            paths.paired_path(self.sail,self.c,q,self.c.paths[statement.line])
            val = self.value(paths.source_expr(expr),n,statement.line)
        else:
            active = []
            for path,n,m,a,_,_ in self.entries(name,y,0):
                if name=="scale" and n>=sl and m<cl:
                    # The emitted switch rereads scale after skipping an earlier
                    # arm. Its writes and this read have opposite path literals.
                    check(any((test,point,not side) in self.c.paths[cl]
                              for test,point,side in self.c.paths[m]),
                          "overlapping scale write")
                    continue
                check((n<sl)==(m<cl),"different write prefix "+name)
                if n<sl:
                    active.append((self.guard(path),self.value(a,n,m)))
            check(active,"uninitialized local "+name)
            first = active[0][0]
            gate = ("reply","condition")
            if first==gate:
                check(self.c.paths[cl] and self.c.paths[cl][0][2] and
                      self.c.pred(*self.c.paths[cl][0][:2])==("condition",),
                      "local outside condition")
                active = [(integer(1) if g==gate else g[2],v) for g,v in active
                          if g==gate or g[:2]==("and",gate)]
                check(len(active)==sum(n<sl for _,n,*_ in self.entries(name,y,0)),
                      "partial condition on local")
            elif first!=integer(1):
                check(len(active)==2 and active[1][0]==("eq",first,integer(0)),
                      "uncovered read of "+name)
            val = active[0][1]
            for g,v in active[1:]:
                val = ("if",g,v,val)
        self.prior[cache] = val
        return val

    def value(self,expr,sl,cl):
        op,*args = expr
        rec = lambda a:self.value(a,sl,cl)
        if op=="id":
            name, = args
            if name in self.fields:
                check(name not in self.c.rows,"overwritten field")
                return ("field",*self.fields[name])
            if name in self.tags:
                kind,n = self.tags[name]
                return ("tag",kind,n)
            return self.local(name,sl,cl)
        if op=="lit":
            n, = args
            return ("bits",len(n)-2,int(n,2)) if n.startswith("0b") else integer(int(n))
        if op=="bool":
            check(args[0] in ("true","false"),"invalid Boolean")
            return integer(int(args[0]=="true"))
        if op in ("bits_zero","undefined","undefined_bits","undefined_enum","zeros"):
            if op=="bits_zero":
                return ("bits",args[0],0)
            if op=="undefined_enum":
                return ("tag",args[0].removeprefix("zundefined_").replace("zz","z"),0)
            return integer(0)
        if op=="signed":
            item = rec(args[0])
            return ("signed",width(item),item)
        if op=="unsigned":
            return rec(args[0])
        if op=="concat":
            x,y = map(rec,args)
            check(width(x)+width(y)<=64,"wide concatenation")
            return ("join",width(y),x,y)
        if op in ("slice","bit"):
            base = rec(args[0])
            if op=="slice":
                hi,lo = (int(v[1]) for v in args[1:])
            else:
                hi = lo = args[1]
            check(0<=lo<=hi<width(base),"out-of-range selector")
            return ("slice",lo,hi-lo+1,base)
        if op in OPS:
            if op=="sign_extend":
                n = width(rec(args[0]))
                return ("extend",n,*map(rec,args))
            return (op,*map(rec,args))
        if op=="constraint":
            return ("reply",args[0])
        if op in ("first","second"):
            branch = args[0]
            check(branch[0] in EXTERNAL,"not a helper")
            return ("reply",op+"_"+branch[0],*map(rec,branch[1:]))
        check(op in EXTERNAL,"unrecognized operation "+op)
        return ("reply",op,*map(rec,args))

    def guard(self,path):
        return both((self.value(q,n,m),ok) for q,ok,n,m in path)

    def project(self,x,y,i):
        rows = self.entries(x,y,i)
        projected = tuple((self.guard(path),self.value(a,n,m))
                          for path,n,m,a,_,_ in rows)
        return projected
