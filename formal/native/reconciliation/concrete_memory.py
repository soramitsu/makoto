"""Record the byte order and effects of the pinned runtime's external RAM accesses."""
from collections import Counter
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

from open_operands import check,read
from operand_proofs import digest
import integrated_policy as policy

# The original parent writes and flushes "<target> <copy> " before each fork.
# Only one child is running. Its entry is shorter than the file buffer and
# the child does not flush the report until after the target has returned.
# Use that independently known file length as a row label and reject any
# offset other than the exact end of the expected header.
SUFFIX = b"""
#include <sys/stat.h>
#include <unistd.h>
static void record_byte(char op, uint64_t address, uint64_t value)
{
  struct stat info;
  if (stat("memory.log", &info) || info.st_size <= 0 || value > 255) _exit(91);
  if (dprintf(STDOUT_FILENO, "%llu %c %llu %llu\\n",
              (unsigned long long)info.st_size, op,
              (unsigned long long)address, (unsigned long long)value) < 0)
    _exit(92);
}

void write_mem(uint64_t address, uint64_t byte)
{
  raw_write_mem(address, byte);
  record_byte('W', address, (uint8_t)byte);
}

uint64_t read_mem(uint64_t address)
{
  uint64_t value = raw_read_mem(address);
  record_byte('R', address, value);
  return value;
}
"""


def loop_parameters(rts):
    """Fail closed on changes to the three loops represented in Lean.

    Parse the loop headers, bounds, address expressions and data operations
    inside their actual definitions. The file pin also covers the remaining
    runtime code and the platform adapters.
    """
    source = re.sub(r"/\*.*?\*/|//[^\n]*"," ",rts.decode(),flags=re.S)
    def body(name):
        forms = re.findall(r"^\w+ "+name+r"\([^)]*\)\s*\{(.*?)^}",source,re.M|re.S)
        check(len(forms)==1,"RAM function "+name)
        return " ".join(forms[0].split())

    def parse(name,pattern):
        match = re.fullmatch(pattern,body(name))
        check(match,"RAM loop "+name)
        return match.groups()

    common = (r"uint64_t addr = mpz_get_ui\(\*addr_bv\.bits\); "
              r"uint64_t data_size = mpz_get_ui\(data_size_mpz\); ")
    low,mask,shift = parse("write_ram",common+
        r"mpz_t buf; mpz_init_set\(buf, \*data\.bits\); uint64_t byte; "
        r"for\(uint64_t i = (\d+); i < data_size; \+\+i\) \{ "
        r"byte = mpz_get_ui\(buf\) & (0x[0-9A-F]+); write_mem\(addr \+ i, byte\); "
        r"mpz_fdiv_q_2exp\(buf, buf, (\d+)\); \} mpz_clear\(buf\); return true;")
    init,index,fast,fastLen = parse("fast_read_ram",
        r"uint64_t r = (\d+); uint64_t byte; "
        r"for\(uint64_t i = \(uint64_t\) data_size; i > 0; --i\) \{ "
        r"byte = read_mem\(addr \+ \(i - (\d+)\)\); r = r << (\d+); r = r \+ byte; \} "
        r"sbits res = \{\.len = \(uint64_t\)data_size \* (\d+), \.bits = r \}; return res;")
    zero,slowLen,offset,slow = parse("read_ram",common+
        r"mpz_set_ui\(\*data->bits, (\d+)\); data->len = data_size \* (\d+); "
        r"mpz_t byte; mpz_init\(byte\); for\(uint64_t i = data_size; i > 0; --i\) \{ "
        r"mpz_set_ui\(byte, read_mem\(addr \+ \(i - (\d+)\)\)\); "
        r"mpz_mul_2exp\(\*data->bits, \*data->bits, (\d+)\); "
        r"mpz_add\(\*data->bits, \*data->bits, byte\); \} mpz_clear\(byte\);")
    adapter = body("platform_read_mem")
    fastGuard = re.match(
        r"sbits sdata; uint64_t len = mpz_get_ui\(n\); if \(len <= (\d+)\) \{ "
        r"sdata = fast_read_ram\(len, addr.bits\); "
        r"RECREATE_OF\(lbits, sbits\)\(data, sdata, true\); \} else \{ ",adapter)
    check(fastGuard and "read_ram(data, mpz_addr_size, n," in adapter and
          "write_ram(mpz_addr_size, n," in body("platform_write_mem"),"RAM adapter")
    fields = tuple(int(x,0) for x in (low,mask,shift,init,index,fast,fastLen,zero,slowLen,offset,slow,fastGuard[1]))
    check(fields==(0,255,8,0,1,8,8,0,8,1,8,8),"RAM loop parameters")
    return fields


def check_loops(rts):
    loop_parameters(rts)
    for old,new in [(b"i < data_size; ++i",b"i < data_size; --i"),
                    (b"mpz_get_ui(buf) & 0xFF",b"mpz_get_ui(buf) & 0x7F"),
                    (b"mpz_fdiv_q_2exp(buf, buf, 8)",b"mpz_fdiv_q_2exp(buf, buf, 7)"),
                    (b"r = r << 8",b"r = r << 9"),
                    (b"read_mem(addr + (i - 1))",b"read_mem(addr + (i - 0))"),
                    (b"if (len <= 8)",b"if (len <= 9)")]:
        check(old in rts,"inactive RAM edit")
        try:
            loop_parameters(rts.replace(old,new))
        except ValueError as exc:
            check(str(exc).startswith("RAM loop"),"wrong RAM edit rejection")
            continue
        raise ValueError("accepted RAM edit")


def instrument(rts):
    """Wrap exactly the two definitions. Calls elsewhere still use the public ABI."""
    check(digest(rts)==policy.build.RUNTIME["rts.c"],"RAM source")
    check_loops(rts)
    for sig in (b"void write_mem(uint64_t address, uint64_t byte)",
                b"uint64_t read_mem(uint64_t address)"):
        head = b"\n"+sig+b"\n{"
        check(rts.count(head)==1,"RAM definition")
        renamed = b"static "+sig.replace(b" ",b" raw_",1)
        check(renamed not in rts,"RAM wrapper collision")
        rts = rts.replace(head,b"\n"+sig+b";\n"+renamed+b"\n{")
    return rts+SUFFIX


def markers(inputs,plain,targets=2090):
    rows = list(struct.iter_unpack("<35q",inputs))
    check(len(rows)==targets*4,"RAM input count")
    result = {}
    offset = 0
    for i,(request,line) in enumerate(zip(rows,plain.splitlines(keepends=True),strict=True)):
        target,_,copy = request[:3]
        check(target==(i//2)%targets and copy==i%2,"RAM input order")
        if copy:
            check(rows[i-1][:2]+rows[i-1][3:]==request[:2]+request[3:],"different duplicate")
        head = f"{target} {copy} ".encode()
        check(line.startswith(head) and line.endswith(b" status 0\n"),"missing completed row")
        result[offset+len(head)] = i
        offset += len(line)
    check(len(result)==len(rows) and offset==len(plain),"ambiguous row headers")
    return result


def serialize(rows):
    return "".join(f"{i} {len(row)}"+"".join(f" {k} {a} {b}" for k,a,b in row)+"\n"
                   for i,row in enumerate(rows)).encode()


def validate(data,targets=2090):
    """Independently replay each child on fresh, zero-backed, sparse byte RAM."""
    counts = Counter()
    rows = []
    for i,line in enumerate(data.decode("ascii").splitlines()):
        ordinal,count,*words = line.split()
        check(int(ordinal)==i and int(count)*3==len(words),"RAM trace length")
        row,mem = [],{}
        for j in range(0,len(words),3):
            op,address,value = words[j:j+3]
            address,value = int(address),int(value)
            check(0<=address<2**64 and 0<=value<256,"RAM access range")
            if op=="W":
                mem[address] = value
            else:
                check(op=="R" and mem.get(address,0)==value,"RAM read incoherent")
            row.append((op,address,value))
            counts[op] += 1
        rows.append(row)
        counts["accessed"] += int(bool(row))
        counts["written"] += int(bool(mem))
    check(len(rows)==targets*2 and serialize(rows)==data,"noncanonical RAM trace")
    return dict(counts)


def gather(inputs,plain,raw,targets=2090):
    labels = markers(inputs,plain,targets)
    rows = [[] for _ in labels]
    previous = -1
    for line in raw.decode("ascii").splitlines():
        offset,k,a,b = line.split()
        i = labels[int(offset)]
        check(i>=previous,"reordered RAM log")
        rows[i].append((k,int(a),int(b)))
        previous = i
    check(rows[::2]==rows[1::2],"different RAM events in duplicate executions")
    result = serialize(rows[::2])
    validate(result,targets)
    return result


def capture(work,a,model,runtime,driver,inputs,plain,targets=2090):
    """Link the unmodified policy object and driver, observing only rts.c RAM."""
    check(digest(model)==policy.MODEL and
          {k:digest(v) for k,v in runtime.items()}==policy.build.RUNTIME,"wrong RAM model")
    obj = policy.verify_folder(a.build,model,runtime)
    check(driver.count(b'out("%d %lld ",target,input[2]);\n        if(fflush(stream)) return 13;')==1,
          "unrecognized child boundary")
    with TemporaryDirectory(dir=work) as temp:
        root = Path(temp)
        for k,v in runtime.items():
            (root/k).write_bytes(instrument(v) if k=="rts.c" else v)
        (root/"trial.c").write_bytes(driver)
        (root/"armv9.o").write_bytes(obj)
        gmp = a.gmp.resolve()
        subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                        "-I",gmp/"include","trial.c",*policy.build.SOURCES,"armv9.o",
                        "-L",gmp/"lib","-lgmp","-lz","-o","trial"],cwd=root,check=True)
        run = subprocess.run(["./trial","memory.log"],cwd=root,input=inputs,capture_output=True,
                             timeout=900,check=True)
        check(not run.stderr,"RAM diagnostics "+repr(run.stderr[:200]))
        check(read(root/"memory.log",64<<20)==plain,"RAM observer changed endpoint")
        return gather(inputs,plain,run.stdout,targets)
