"""Prove the inlined prefix, CRC copy and frame stores in the timed release executable."""

from flow import signed
from macho import require
from prepared_frame import FramePath, MASK, Stack, Word, lit


class ReleaseFrame(FramePath):
    requires = ["the timed read/copy CRC64 helper"]

    def __init__(self, *args):
        super().__init__(*args)
        self.caller_instructions = 0
        self.crc_calls = 0
        self.zero_calls = 0

    def nested_target(self, dest):
        # Every linked local caller is executed instruction by instruction.
        # Only the independently verified CRC helper uses a call summary.
        if dest == self.image.address("_mk_crc64_update") or dest not in self.image.starts:
            return None
        name, _ = self.image.function(dest)
        require(name.startswith("_mk_"), "unrecognized local frame callee")
        return name

    def call(self, dest):
        self.checksum_or_zero(dest)
        if dest == self.image.address("_mk_crc64_update"):
            self.crc_calls += 1
        else:
            self.zero_calls += 1

    def summarize_block(self, symbol, pc, code):
        # This hook is invoked for every caller and inlined-path word before
        # normal decoding, including for the instructions handled here.
        self.caller_instructions += 1
        word = code[pc]
        if word & 0xffe00c00 == 0x38000400:  # STRB Wt,[Xn],#simm9
            src, base = word & 31, (word >> 5) & 31
            require(base not in (31, src), "unpredictable postindexed store")
            self.access(self.get(base), 1, self.resize(self.get(src), 8))
            self.reg[base] = self.op(self.get(base), "+", lit(signed((word >> 12) & 511, 9)))
            self.seen.add((symbol,pc))
            return pc + 1
        if word & 0xffe0fc00 == 0xf8206800:  # STR Xt,[Xn,Xm,LSL #0]
            src, base, index = word & 31, (word >> 5) & 31, (word >> 16) & 31
            self.access(self.op(self.get(base,True),"+",self.get(index)),8,self.get(src))
            self.seen.add((symbol,pc))
            return pc + 1
        return None

    def eq(self, a, b):
        if isinstance(a, Word) and isinstance(b, Word):
            require(a.sample == b.sample, "release frame path violates its contract")
        super().eq(a, b)

    def finish(self):
        self.trace("_makoto_encode_prepared")
        require(self.sp == Stack(0) and all(self.reg.get(i)==v for i,v in self.saved.items()),
                "release frame ABI mismatch")
        self.eq(self.reg[0],self.used)
        events = iter(self.events)
        for i in range(self.width):
            kind, address, size, octet = next(events)
            require(kind == "store" and size == 1, "missing compact prefix store")
            self.eq(address,self.op(self.op(self.out,"+",self.start),"+",lit(i)))
            value = self.op(self.n,">>>",lit(7*i))
            if i+1 < self.width:
                value = self.op(value,"|||",lit(128))
            self.eq(self.resize(octet,8),self.resize(value,8))
        for seed,base,count,dest in ([(lit(MASK),self.op(self.out,"+",self.start),lit(self.width),lit(0)),
                                      (self.prefix_crc,self.src,self.n,self.body)] if self.nonempty else
                                     [(lit(MASK),self.op(self.out,"+",self.start),lit(1),lit(0))]):
            kind,*args = next(events)
            require(kind == "crc", "wrong CRC order")
            for actual, expected in zip(args,(seed,base,count,dest),strict=True):
                self.eq(actual,expected)

        def octets(value,count):
            return [self.resize(self.op(value,">>>",self.resize(lit(8*i),value.term.width)),8)
                    for i in range(count)]

        checksum = self.op(lit(MASK),"^^^",self.final_crc)
        header = ([self.resize(lit(x),8) for x in b"NRT0\0\0"] + octets(self.schema_value,16) +
                  [self.resize(lit(0),8)] + octets(self.payload,8) + octets(checksum,8) + [self.resize(lit(2),8)])
        touched = set()
        padded = False
        for kind,addr,*args in events:
            if kind == "zero":
                require(self.padded and not padded and len(args)==1,"unexpected padding")
                self.eq(addr,self.op(self.out,"+",lit(40)))
                self.eq(args[0],self.op(self.start,"-",lit(40)))
                padded = True
                continue
            require(kind == "store","unexpected release frame effect")
            size,value = args
            offset = addr.sample - self.out.sample
            require(0 <= offset <= 40-size,"store outside header")
            self.eq(addr,self.op(self.out,"+",lit(offset)))
            for i,octet in enumerate(octets(value,size),offset):
                require(i not in touched,"duplicate header store")
                self.eq(octet,header[i])
                touched.add(i)
        require(touched == set(range(40)) and padded == self.padded,"incomplete frame")
        return self.obligation()

    def failed_return(self, direct):
        # The preflight theorem proves the initial failed bit on the direct edge.
        self.sp = Stack(-128)
        self.reg = dict(self.saved)
        self.reg.update({i:object() for i in (19,20,29,30)})
        self.reg[29] = Stack(-16)
        for offset,regs in [(96,(20,19)),(112,(29,30))]:
            for i,r in enumerate(regs):
                self.access(Stack(-128+offset+8*i),8,self.saved[r])
        self.access(Stack(-112),8,lit(0))
        if direct:
            self.access(Stack(-80),1,lit(1))
        self.domain = []
        self.trace("_makoto_encode_prepared",112 if direct else 110)
        require(self.sp==Stack(0) and not self.events and
                all(self.reg.get(r)==v for r,v in self.saved.items()),
                "release rejection modified memory or caller state")
        self.eq(self.reg[0],lit(0))
        return self.obligation("rfl")
