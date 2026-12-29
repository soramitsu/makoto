"""Executable integer and register semantics of the selected Sail expression trees."""
import operator

from execution_dimensions import check


def mask(w):
    check(0<=w<=128,"invalid width")
    return (1<<w)-1


class Bits(int):
    def __new__(cls,n,w):
        value = int.__new__(cls,n&mask(w))
        value.w = int(w)
        return value


def signed(x):
    check(isinstance(x,Bits) and x.w>0,"missing signed width")
    return int(x)-(1<<x.w) if x>>(x.w-1) else int(x)


def sat(v,n,is_signed):
    low,high = (-(1<<(n-1)),(1<<(n-1))-1) if is_signed else (0,mask(n))
    return max(low,min(v,high))


def shift(x,k,n,c=0):
    check(0<=k<=4 and n>=0 and (k!=4 or n==1),"shift domain")
    if k==0: result = x<<n
    if k==1: result = x>>n
    if k==2: result = signed(x)>>n
    if k==3:
        n %= x.w
        result = (x>>n)|(x<<(x.w-n))
    if k==4: result = (x>>1)|(c<<(x.w-1))
    return Bits(result,x.w)


def flags(result,carry,overflow):
    return Bits(8*(result>>(result.w-1))+4*(not result)+2*carry+overflow,4)


def add(x,y,c):
    check(x.w==y.w and c in (0,1),"AddWithCarry")
    total = x+y+c
    v = Bits(total,x.w)
    return v,flags(v,total>>x.w,signed(v)!=signed(x)+signed(y)+c)


def condition(code,s):
    n,z,c,v = (s[k] for k in "NZCV")
    ok = [z,c,n,v,c and not z,n==v,n==v and not z,True][code//2]
    return int(not ok if code%2 and code!=15 else ok)


def assign(x,hi,lo,v):
    w = hi-lo+1
    size = getattr(x,"w",32)
    check(0<=lo<=hi<size and 0<=v<=mask(w),"bad field assignment")
    return Bits((x&~(mask(w)<<lo))|(v<<lo),size)


def divide(x,y):
    check(y!=0,"zero divisor")
    return (abs(x)//abs(y))*(-1 if (x<0)!=(y<0) else 1)


ALU = {"+":lambda x,y:Bits(x+y,x.w) if isinstance(x,Bits) else x+y,"-":operator.sub,"*":operator.mul,">>":operator.rshift,
       "<<":operator.lshift,"MOD":operator.mod,"DIV":operator.floordiv,"wireDiv":divide,
       "==":operator.eq,"!=":operator.ne,"<":operator.lt,"<=":operator.le,">=":operator.ge,
       "Max":max,"Min":min,"Abs":abs,"not":operator.not_,"with":assign,"SInt":signed,
       "UInt":int,"Real":int,"Bit":lambda x:Bits(x,1),
       "SignExtend":lambda x,w:Bits(signed(x),w),"ZeroExtend":Bits,
       "undefined":lambda w:Bits(0,w),"undef":lambda w:Bits(0,w),"Zeros":lambda w:Bits(0,w),
       "update":lambda x,i,y:assign(x,i,i,y),"not_vec":lambda x:Bits(~x,x.w),
       "EOR":lambda x,y:Bits(x^y,x.w),"&":lambda x,y:Bits(x&y,x.w),
       "|":lambda x,y:Bits(x|y,x.w),"slice":lambda x,h,l:Bits(x>>l,h-l+1),
       "Replicate":lambda x,n:Bits(x*mask(n),n),"field":lambda x,i:x[i]}


def cat(x,y):
    # The only bare literal in concatenation is the two low zeros of NZCV.
    check(isinstance(y,Bits) or y==0,"unknown concatenation width")
    w = getattr(y,"w",2)
    return Bits((x<<w)|y,x.w+w)


ALU["@"] = cat
FLAGS = dict(N=(3,1),Z=(2,1),C=(1,1),V=(0,1),Q=(4,1),GE=(5,4))


class Machine:
    def __init__(self,regs,pc,sp,nzcv,args,enums,stats):
        self.r = list(regs)
        self.pc,self.sp,self.args,self.enums = pc,sp,args,enums
        self.flag = {key:Bits(nzcv>>i,w) for key,(i,w) in FLAGS.items()}
        self.stats = stats
        self.current,self.index,self.responses = {},{},{}
        self.written = set()

    def result(self):
        packed = sum(self.flag[k]<<i for k,(i,w) in FLAGS.items())
        return (self.pc,self.sp,packed,*self.r)

    def x(self,i,w):
        check(0<=i<=31 and w in (8,16,32,64),"X read")
        return Bits(0 if i==31 else self.r[i],w)

    def operation(self,k,a):
        self.stats[k] += 1
        if k=="assert":
            check(a==[1],"failed assertion")
        elif k=="zR_read":
            check(0<=a[0]<15,"R read")
            return Bits(self.r[a[0]],32)
        elif k=="zX_read":
            return self.x(*a)
        elif k=="zSP_read": return Bits(self.sp,64)
        elif k=="zPC_read": return Bits(self.pc,64)
        elif k=="zSP_set": self.sp = Bits(a[0],64)
        elif k=="zR_set":
            i,v = a
            check(0<=i<15,"R write")
            self.written.add(i)
            self.r[i] = assign(Bits(self.r[i],64),31,0,Bits(v,32))
        elif k=="zX_set":
            i,w,v = a
            check(0<=i<=31 and w in (32,64),"X write")
            if i!=31:
                self.written.add(i)
                self.r[i] = Bits(v,w)
        elif k=="zShift": return shift(*a)
        elif k=="zShiftReg": return shift(self.x(a[0],a[3]),a[1],a[2])
        elif k=="zROR": return shift(a[0],3,a[1])
        elif k=="zExtendReg":
            i,ext,n,w = a
            check(0<=n<=4 and 0<=ext<8,"extend")
            src = Bits(self.x(i,w),min(8<<(ext%4),w-n))
            return Bits((signed(src) if ext<4 else src)<<n,w)
        elif k=="zAddWithCarry": return add(*a)
        elif k=="zConditionHolds": return condition(a[0],self.flag)
        elif k=="zIsZero": return int(a[0]==0)
        elif k=="zIsZeroBit": return Bits(a[0]==0,1)
        elif k=="zCountLeadingZeroBits": return a[0].w-a[0].bit_length()
        elif k=="zCountLeadingSignBits":
            x, = a
            return x.w-1-(x if signed(x)>=0 else Bits(~x,x.w)).bit_length()
        elif k=="zBitCount": return a[0].bit_count()
        elif k=="zBitReverse":
            x, = a
            return Bits(int(f"{x:0{x.w}b}"[::-1],2),x.w)
        elif k=="zasl_Int": return int(a[0]) if a[1] else signed(a[0])
        elif k=="zRoundTowardsZero": return a[0]
        elif k in ("zSignedSat","zUnsignedSat","zSignedSatQ","zZeroUnsignedSatQ"):
            x,n = a[:2]
            y = sat(x,n,k.startswith("zSigned"))
            v = Bits(y,a[2] if len(a)==3 else n)
            return (v,int(y!=x)) if k.endswith("Q") else v
        else: raise ValueError("unhandled call "+k)

    def expr(self,x):
        if type(x)==int: return x
        if type(x)==str: return self.enums[x]
        op,*a = x
        if op=="arg": return self.args[a[0]]
        if op=="reply": return self.responses[a[0]]
        if op=="index": return self.index[a[0]]
        if op in ("carry","exit"): return self.current[a[0]][a[1]]
        if op=="ite": return self.expr(a[1] if self.expr(a[0]) else a[2])
        if op=="andThen": return self.expr(a[0]) and self.expr(a[1])
        if op=="orElse": return self.expr(a[0]) or self.expr(a[1])
        return ALU[op](*(self.expr(v) for v in a))

    def block(self,code):
        for row in code:
            op,k,*a = row
            if op=="call":
                self.responses[k] = self.operation(a[0],[self.expr(x) for x in a[1]])
            elif op=="read":
                self.responses[k] = (0 if a[0]=="zSPESampleInFlight" else
                                     self.flag[a[0].removeprefix("zPSTATE.z")])
            elif op=="write":
                f = k.removeprefix("zPSTATE.z")
                self.flag[f] = Bits(self.expr(a[0]),FLAGS[f][1])
                self.stats[k] += 1
            elif op=="branch":
                yes = self.expr(k)
                check(yes in (0,1),"nonboolean guard")
                self.stats["then" if yes else "else"] += 1
                self.block(a[0 if yes else 1])
            elif op=="loop":
                lo,hi,inc,before,body,after = a
                self.current[k] = [self.expr(x) for x in before]
                check(inc==1,"loop step")
                for i in range(self.expr(lo),self.expr(hi)+1):
                    self.stats["iterations"] += 1
                    self.index[k] = i
                    self.block(body)
                    self.current[k] = [self.expr(x) for x in after]
            else: raise ValueError("unknown event "+op)
