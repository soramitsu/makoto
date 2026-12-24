"""Independent syntax trees for the execution bodies in the two pinned inputs."""
import re

import decode_syntax as syntax
from execution_helpers_paths import HelperReader
from open_operands import check


class Expressions:
    def expr(self,minimum=0):
        if self.eat("("):
            if self.eat(")"):
                x = ("unit",)
            else:
                x = self.expr()
                if not self.c and self.eat(":"):
                    x = ("typed",x,self.ident())
                if self.eat(","):
                    check(not self.c,"comma operator")
                    x = ("tuple",x,*self.args(self.expr))
                else:
                    self.take(")")
        elif self.eat("match"):
            expr = self.expr()
            self.take("{")
            x = ("case",expr,self.args(self.arm,"}"))
        elif self.eat("!"):
            x = ("not",self.expr(22))
        elif self.eat("-"):
            x = ("neg",self.expr(22))
        elif self.eat("&"):
            check(self.c,"address in Sail")
            if self.eat("("):
                self.expect("( &")
                base = self.ident()
                self.expect(") - >")
                x = ("ref",base+"."+self.ident())
                self.take(")")
            else:
                x = ("ref",self.ident())
        elif self.eat("if"):
            check(not self.c,"inline C conditional")
            cond = self.expr()
            self.take("then")
            yes = self.value_expr()
            self.take("else")
            x = ("if",cond,yes,self.value_expr())
        elif self.eat("["):
            check(not self.c,"unexpected C array")
            x = self.expr()
            if self.eat("with"):
                pos = self.expr()
                end = self.expr() if self.eat("..") else pos
                self.take("=")
                x = ("with",x,pos,end,self.expr())
            else:
                x = ("pack",x)
            self.take("]")
        elif self.eat("let"):
            check(not self.c,"C binding")
            name = self.typed()
            self.take("=")
            val = self.expr()
            self.take("in")
            x = ("let",name,val,self.block())
        elif self.peek()[0].isdigit():
            x = ("lit",self.take())
        elif self.peek().startswith('"'):
            x = ("string",self.take())
        elif self.eat("{"):
            x = ("set",self.args(self.expr,"}"))
        else:
            k = self.ident()
            if self.c and k in syntax.MACROS:
                self.take("(")
                k += ":"+":".join(self.args(self.ident))
            x = ("call",k,self.args(self.expr)) if self.eat("(") else ("var",k)
        while self.peek() in ("[","."):
            if self.eat("."):
                key = self.ident()
                x = ("var",x[1]+"."+key) if x[0]=="var" else ("member",x,key)
            else:
                self.take("[")
                hi = self.expr()
                x = ("slice",x,hi,self.expr()) if self.eat("..") else ("at",x,hi)
                self.take("]")
        if not self.c and x[0]=="case" and self.eat(":"):
            x = ("typed",x,self.ident())
        prec = C_OPS if self.c else S_OPS
        while (n:=prec.get(self.peek(),-1))>=minimum:
            if self.peek()=="in" and (self.peek(1)!="{" or not self.peek(2)[0].isdigit()):
                break
            op = self.take()
            x = (op,x,self.expr(n+1))
        return x


C_OPS = {k:v*2 for k,v in syntax.C.items()} | {"wireXor":7}
S_OPS = syntax.SAIL | {">>":5,"wireDiv":7,"wirePower":8}


class Sail(Expressions,syntax.Reader):
    def __init__(self,text):
        check("wire" not in text,"reserved token")
        text = re.sub(r'"(?:[^"\\]|\\.)*"|[/^?]',lambda m:
            {"/":" wireDiv ","^":" wirePower ","?":"wireBound"}.get(m[0],m[0]),text)
        super().__init__("{"+text+"}",False)
        self.execution = True

    def arm(self):
        if self.eat("wireBound"):
            self.take("if")
            test = self.expr()
            self.take("=>")
            return ("bound",test),self.block()
        if self.peek(1)=="=>" and self.peek(2) in ("true","false"):
            key = self.take()
            self.take("=>")
            return key,(("eval",self.expr()),)
        return super().arm()

    def s_stmt(self):
        if self.peek() in ("true","false") and self.peek(1) in (",","}"):
            return ("eval",self.expr())
        if self.eat("while"):
            cond = self.expr()
            self.take("do")
            return ("while",cond,self.block())
        if self.peek()=="(" and self.peek(2)=="@":
            dest = self.expr()
            self.take("=")
            return ("pairwrite",dest,self.expr())
        if self.peek()!="if" and self.peek(1)=="[":
            dest = self.expr()
            if self.eat("="):
                return ("replace",dest,self.expr())
            return ("eval",dest)
        if self.eat("foreach"):
            self.take("(")
            k = self.ident()
            self.take("from")
            u = self.expr()
            self.take("to")
            v = self.expr()
            self.take("by")
            step = self.expr()
            self.take("in")
            order = self.take()
            check(order in ("inc","dec"),"loop order")
            self.take(")")
            return ("each",k,u,v,step,order,self.block())
        if self.peek()=="let" and self.peek(1).startswith("'") and self.peek(4)=="in":
            return ("eval",self.expr())
        if self.peek(1)==".":
            k = self.expr()
            if self.eat("="):
                if k[0] in ("at","slice"):
                    return ("replace",k,self.expr())
                check(k[0]=="var","bad destination")
                return ("assign",k[1],self.expr(),False)
            return ("eval",k)
        if self.peek() not in ("if","match","let") and self.peek(1)=="(":
            v = self.expr()
            if self.eat("="):
                check(v[0]=="call" and ("_set" in v[1] or "_write" in v[1]),"expected write")
                v = ("call",v[1],v[2]+(self.expr(),))
            return ("eval",v)
        before = self.pos
        x = super().s_stmt()
        if x[0]=="assign":
            if self.peek()=="in" and self.tokens[before]=="let":
                self.take("in")
                return ("eval",("let",x[1],x[2],self.block()))
            if x[2] == ("var","undefined"):
                self.pos = before
                self.eat("let")
                self.ident()
                self.take(":")
                ty = self.expr()
                self.take("=")
                self.take("undefined")
                return ("assign",x[1],("undefined",ty),x[3])
        return x


class C(Expressions,HelperReader):
    def __init__(self,text):
        check("wireXor" not in text,"reserved identifier")
        super().__init__(text.replace("^"," wireXor "),True)

    def c_stmt(self):
        if self.peek() in ("zz5vecz8z5bvz9","real"):
            ty = self.take()
            k = self.ident()
            self.take(";")
            return (("declare",k,ty),)
        return super().c_stmt()


def body(text,c):
    r = C(text) if c else Sail(text)
    if c:
        t,k,args = r.c_head()
        check(t=="unit","unexpected return type")
    block = r.block()
    check(r.peek()=="<end>","trailing tokens")
    return block
