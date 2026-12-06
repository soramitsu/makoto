"""Compare fixed-16-byte-schema frame effects to the three public calls on the same inputs."""
import ctypes as c


class Slice(c.Structure):
    _fields_ = [('ptr',c.POINTER(c.c_uint8)),('length',c.c_size_t)]


class Layout(c.Structure):
    _fields_ = [('tag',c.c_uint32)]


class Writer(c.Structure):
    _fields_ = [('layout',Layout),('align',c.c_size_t),('position',c.c_size_t),
                ('failed',c.c_uint8),('compact',c.c_uint8),('open',c.c_size_t)]


class Text(c.Structure):
    _fields_ = [('bytes',c.c_uint8*65535),('used',c.c_size_t)]


class Optional(c.Structure):
    _fields_ = [('present',c.c_uint8),('value',c.c_size_t)]


class Unit(c.Structure):
    _fields_ = [('sentinel',c.c_uint8)]


def compare_effects(fixed_path,public_path,ids,table_size):
    public = c.CDLL(str(public_path))
    fixed = c.CDLL(str(fixed_path))
    table = (c.c_void_p*table_size).in_dll(public,'makoto_core_entries')
    def call(name,result,*args):
        return c.CFUNCTYPE(result,*args)(table[ids[name]])
    empty = call('text::empty',Text)
    assign = call('text::assign',c.c_uint8,c.POINTER(Text),c.POINTER(Slice))
    start = call('encoder::start',Writer,Layout,c.c_size_t)
    write = call('encoder::write_text',Unit,c.POINTER(Writer),c.POINTER(Slice),c.POINTER(Text))
    seal = call('encoder::seal',Optional,c.POINTER(Writer),c.POINTER(Slice),c.POINTER(Slice))
    u8p = c.POINTER(c.c_uint8)
    prepare = fixed.makoto_prepare
    prepare.argtypes,prepare.restype = [u8p,c.c_size_t],c.c_void_p
    encode = fixed.makoto_encode_prepared
    encode.argtypes,encode.restype = [u8p,c.c_size_t,u8p,c.c_void_p,c.c_size_t],c.c_size_t
    free = fixed.makoto_free
    free.argtypes,free.restype = [c.c_void_p],None
    for invalid in (b'\xff',b'\xe2\x82',b'A'*65536):
        src = (c.c_uint8*len(invalid)).from_buffer_copy(invalid)
        public_value = empty()
        if assign(c.byref(public_value),c.byref(Slice(src,len(invalid)))) or prepare(src,len(invalid)):
            raise ValueError('accepted invalid Text preparation')
    counts = {'accepted':0,'rejected':0,'refused_preparations':3}
    for n in (0,1,8,118,119,120,127,128,4096,16383,16384,65535):
        for unit in (b'A','é'.encode()):
            raw = unit*(n//len(unit))+b'A'*(n%len(unit))
            src = (c.c_uint8*max(1,n)).from_buffer_copy(raw or b'X')
            value = empty()
            prepared = prepare(src,n)
            if not prepared or not assign(c.byref(value),c.byref(Slice(src,n))):
                raise ValueError('failed to prepare valid owned strings')
            try:
                extent = n+256
                buf = c.c_uint8*(extent+31)
                left,right = buf(),buf()
                for align in (0,1,3,4,8,16,32,64,128):
                    prefix = max(1,(n.bit_length()+6)//7)
                    compact_end = 40+prefix+n
                    aligned_end = ((40+align-1)//align*align if align else 40)+prefix+n
                    for capacity in sorted({0,39,40,compact_end-1,compact_end,aligned_end-1,aligned_end,extent}):
                        for seed in (0,193):
                            schema = (c.c_uint8*16)(*((seed+17*j)%256 for j in range(16)))
                            wire_schema = Slice(schema,16)
                            fill = (capacity+align+seed)%256
                            c.memset(left,fill,len(left))
                            c.memset(right,fill,len(right))
                            dest = Slice(left,capacity)
                            writer = start(Layout(1),align)
                            write(c.byref(writer),c.byref(dest),c.byref(value))
                            old = seal(c.byref(writer),c.byref(dest),c.byref(wire_schema))
                            actual = encode(right,capacity,schema,prepared,align)
                            if (old.present not in (0,1) or actual != (old.value if old.present else 0)
                                    or bytes(left)!=bytes(right) or bytes(right)[capacity:]!=bytes([fill])*(len(right)-capacity)):
                                raise ValueError(f'different frame or output mutation at {n=}, {align=}, {capacity=}, {seed=}')
                            counts['accepted' if old.present else 'rejected'] += 1
            finally:
                free(prepared)
    return counts
