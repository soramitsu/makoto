"""Independent ISA results for the four extensions missing on the test CPU."""
import struct

from integrated_float_reference import MASK
from execution_dimensions import check

W = (1<<32)-1
SBOX = bytes.fromhex(
    "d690e9fecce13db716b614c228fb2c052b679a762abe04c3aa44132649860699"
    "9c4250f491ef987a33540b43edcfac62e4b31ca9c908e89580df94fa758f3fa6"
    "4707a7fcf37317ba83593c19e6854fa8686b81b27164da8bf8eb0f4b70569d35"
    "1e240e5e6358d1a225227c3b01217887d40046579fd327524c3602e7a0c4c89e"
    "eabf8ad240c738b5a3f7f2cef96115a1e0ae5da49b341a55ad933230f58cb1e3"
    "1df6e22e8266ca60c02923ab0d534e6fd5db3745defd8e2f03ff6a726d6c5b51"
    "8d1baf92bbddbc7f11d95c411f105ad80ac13188a5cd7bbd2d74d012b8e5b4b0"
    "8969974a0c96777e65b9f109c56ec68418f07dec3adc4d2079ee5f3ed7cb3948")


def extension(op):
    if op.startswith(("sm3","sm4")):
        return op[:3]
    if op.startswith("bf"):
        return "bf16"
    if op in ("smmla","ummla","usmmla","usdot","sudot"):
        return "i8mm"
    return None


def unpack(value,width):
    return [(value>>i)&((1<<width)-1) for i in range(0,128,width)]


def pack(values,width=32):
    return sum((v&((1<<width)-1))<<(j*width) for j,v in enumerate(values))


def elements(frame):
    return [frame[i]|frame[i+1]<<64 for i in range(4,12,2)]


def result(frame,value):
    return (*frame[:4],value&MASK,value>>64,*frame[6:])


def rotate(value,n):
    v = value&W
    return (v<<n)&W | (v>>(32-n))


def sm3(op,word,regs):
    d,n,m,a = [unpack(v,32) for v in regs]
    def permute(v):
        return v^rotate(v,15)^rotate(v,23)
    if op=="sm3ss1":
        return rotate(rotate(n[3],12)+m[3]+a[3],7)<<96
    if op=="sm3partw1":
        x = [permute(d[i]^n[i]^rotate(m[i+1],15)) for i in range(3)]
        return pack(x+[permute(d[3]^n[3]^rotate(x[0],15))])
    if op=="sm3partw2":
        t = [x^rotate(y,7) for x,y in zip(n,m,strict=True)]
        t[3] ^= permute(rotate(t[0],15))
        return pack([x^y for x,y in zip(d,t,strict=True)])
    check(op in ("sm3tt1a","sm3tt1b","sm3tt2a","sm3tt2b"),"SM3 instruction")
    first = op[-2]=="1"
    v = d[1]^d[2]^d[3]
    if op[-1]=="b":
        v = ((d[1]&d[2])|(d[3]&(d[1]|d[2]))) if first else ((d[3]&d[2])|(~d[3]&d[1]))
    z = (v+d[0]+(n[3]^(rotate(d[3],12) if first else 0))+m[(word>>12)&3])&W
    if not first:
        z ^= rotate(z,9)^rotate(z,17)
    return pack([d[1],rotate(d[2],9 if first else 19),d[3],z])


def sm4(op,regs):
    check(op in ("sm4e","sm4ekey"),"SM4 instruction")
    offset = int(op=="sm4ekey")
    a,b,c,d = unpack(regs[offset],32)
    for x in unpack(regs[offset+1],32):
        value = (b^c^d^x).to_bytes(4,"little")
        t = int.from_bytes(bytes(SBOX[k] for k in value),"little")
        a ^= t
        for n in ((13,23) if offset else (2,10,18,24)):
            a ^= rotate(t,n)
        a,b,c,d = b,c,d,a
    return pack([a,b,c,d])


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def matrix(n,m,acc):
    h = len(n)//2
    return [acc[2*i+j]+dot(n[i*h:(i+1)*h],m[j*h:(j+1)*h]) for i in range(2) for j in range(2)]


def integer(op,word,regs,indexed):
    def octets(v,unsigned):
        return [b if unsigned or b<128 else b-256 for b in unpack(v,8)]
    d = unpack(regs[0],32)
    n = octets(regs[1],op.startswith("u"))
    m = octets(regs[2],op.startswith(("um","su")))
    if op.endswith("mla"):
        return pack(matrix(n,m,d))
    lanes = 4 if word&(1<<30) else 2
    group = ((word>>11)&1)*2+((word>>21)&1)
    out = []
    for i in range(lanes):
        j = group if indexed else i
        out.append(d[i]+dot(n[4*i:4*i+4],m[4*j:4*j+4]))
    return pack(out)


def single(v):
    check(abs(v)<1<<24,"inexact binary32 fixture")
    return int.from_bytes(struct.pack("<f",v),"little")


def bfloat(values):
    check(all(abs(v)<256 for v in values),"inexact BF16 fixture")
    return pack([single(v)>>16 for v in values],16)


def bfloat_cases():
    for sign in (0,1,-1):
        d = [sign*i for i in (1,7,8,-11)]
        n = [sign*i for i in (-1,2,3,-4,5,6,-7,8)]
        m = [sign*i for i in (11,-13,17,19,23,-29,31,37)]
        for conversion in (False,True):
            v0 = pack(map(single,d))
            v1 = pack(map(single,n[:4])) if conversion else bfloat(n)
            v2 = bfloat(m)
            frame = (0,0,0,0,v0&MASK,v0>>64,v1&MASK,v1>>64,v2&MASK,v2>>64,0,0,9,0,0)
            yield frame,(d,n,m),conversion


def bf(op,word,values,indexed):
    d,n,m = values
    q = (word>>30)&1
    i = ((word>>11)&1)*2+((word>>21)&1)
    if op=="bfcvt":
        return bfloat(n[:1])
    if op=="bfcvtn":
        value = bfloat(n[:4])
        return value if not q else (value<<64)|(pack(map(single,d))&MASK)
    if op=="bfmmla":
        summed = matrix(n,m,d)
    elif op=="bfdot":
        summed = []
        for e in range(4 if q else 2):
            j = i if indexed else e
            summed.append(d[e]+dot(n[2*e:2*e+2],m[2*j:2*j+2]))
    else:
        check(op=="bfmlal","BF16 instruction")
        idx = 2*i+((word>>20)&1)
        summed = [d[e]+n[2*e+q]*m[idx if indexed else 2*e+q] for e in range(4)]
    return pack(map(single,summed))


def predict(op,word,indexed,frame):
    ext = extension(op)
    regs = elements(frame)
    if ext=="sm3":
        value = sm3(op,word,regs)
    elif ext=="sm4":
        value = sm4(op,regs)
    else:
        check(ext=="i8mm","unsupported extension")
        value = integer(op,word,regs,indexed)
    return result(frame,value)
