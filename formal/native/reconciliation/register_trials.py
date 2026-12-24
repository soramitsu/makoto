"""Exercise every emitted bitfield helper against an independent bit-index oracle."""
import struct
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

import barrier_effects as b

check, digest, read, gen = b.check, b.digest, b.read, b.gen
OBJECTS = dict(zip((*b.BUILDS,"stock"),
                   (*b.OBJECTS,"52a08918ca7be01d4b5d84300778d276e74c75b5e55900aa24976f8e76798d60")))
MASK = (1 << 64)-1


def program(rows):
    types = {}
    declarations = []
    cases = []
    for j,(k,f) in enumerate(sorted(rows.items())):
        tag = b.edges.formals.encode(f.struct)
        getter = k.startswith("z_get_")
        wide = f.width > 64
        types[tag] = "lbits" if wide else "uint64_t"
        if getter:
            decl = f"uint64_t {k}(struct {tag});"
            actual = f"lo = {k}(x);"
        elif wide:
            decl = f"void {k}(struct {tag} *, struct {tag}, uint64_t);"
            actual = f"""struct {tag} y = {{ dst }};
              {k}(&y,x,v);
              if (y.zbits.len != 128 || y.zbits.bits != dst.bits ||
                  mpz_sgn(*dst.bits)<0 || mpz_sizeinbase(*dst.bits,2)>128) return 3;
              lo = mpz_get_ui(*dst.bits);
              mpz_fdiv_q_2exp(t,*dst.bits,64);
              hi = mpz_get_ui(t);"""
        else:
            decl = f"struct {tag} {k}(struct {tag},uint64_t);"
            actual = f"lo = {k}(x,v).zbits;"
        declarations.append("extern "+decl)
        init = "src" if wide else "word[2]"
        cases.append(f"case {j}: {{ struct {tag} x = {{ {init} }}; {actual} break; }}")
    defs = [f"struct {name} {{ {ty} zbits; }};" for name,ty in sorted(types.items())]
    return "\n".join(['#include "sail.h"', '#include <stdio.h>',
        'extern void model_init(void);', 'extern void model_fini(void);',
        '_Static_assert(sizeof(unsigned long) == 8, "LP64");',*defs,*declarations,r"""
int main(void) {
    model_init();
    lbits src, dst;
    CREATE(lbits)(&src);
    CREATE(lbits)(&dst);
    mpz_t original, t;
    mpz_inits(original,t,NULL);
    uint64_t word[4];
    for (;;) {
        size_t n=fread(word,sizeof(uint64_t),4,stdin);
        if (!n && feof(stdin)) break;
        if (n!=4) return 1;
        uint64_t hi=0,lo=0,v=word[3];
        mpz_import(original,2,1,sizeof(uint64_t),0,0,&word[1]);
        mpz_set(*src.bits,original);
        src.len=128;
        dst.len=0;
        mpz_set_si(*dst.bits,-1);
        switch(word[0]) {""",*cases,r"""
        default: return 2;
        }
        if (mpz_cmp(*src.bits,original) || src.len!=128) return 4;
        uint64_t answer[2]={hi,lo};
        if (fwrite(answer,sizeof(uint64_t),2,stdout)!=2) return 5;
    }
    mpz_clears(original,t,NULL);
    KILL(lbits)(&dst);
    KILL(lbits)(&src);
    model_fini();
    return fflush(stdout) != 0;
}
"""])


def samples(rows):
    """All one-hot and one-cold inputs. Include each incoming field bit too."""
    src, out = bytearray(), bytearray()
    for j,(name,f) in enumerate(sorted(rows.items())):
        positions = [i for h,l in reversed(f.pieces) for i in range(l,h+1)]
        setter = name.startswith("z_update_")
        full = (1 << f.width)-1
        ones = (1 << len(positions))-1
        alt = full//3
        def cases():
            yield 0,0
            yield full,ones
            yield alt,ones//3
            yield full^alt,ones^(ones//3)
            for i in range(f.width):
                yield 1<<i,ones
                yield full^(1<<i),0
            if setter:
                for i in range(len(positions)):
                    yield 0,1<<i
                    yield full,ones^(1<<i)
        for word,arg in cases():
            src.extend(struct.pack("<QQQQ",j,word>>64,word&MASK,arg))
            result = word if setter else 0
            for index,bit in enumerate(positions):
                if setter:
                    if arg >> index & 1:
                        result |= 1 << bit
                    else:
                        result &= ~(1 << bit)
                elif word >> bit & 1:
                    result |= 1 << index
            out.extend(struct.pack("<QQ",result>>64,result&MASK))
    return bytes(src), bytes(out)


def run(packet, rows, kind, obj, gmp, clang, folder):
    check(gen.file_sha(obj) == OBJECTS[kind], "wrong register object "+kind)
    data, expected = samples(rows)
    driver = program(rows)
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
        for name,pin in b.boot.reset.NEW_RUNTIME.items():
            (work/name).write_bytes(b.boot.reset.checked(work/"lib"/name,pin))
        (work/"fields.c").write_text(driver)
        command = [clang,"-O0","-DHAVE_SETCONFIG","-I",gmp/"include","fields.c","elf.c","rts.c",
                   "sail.c","sail_failure.c","sail_config.c","cJSON.c",obj.resolve(),"-L",gmp/"lib",
                   "-lgmp","-lz","-o","fields"]
        subprocess.run(command,cwd=work,check=True)
        exe = work/"fields"
        cp = subprocess.run([exe],cwd=work,input=data,capture_output=True,timeout=120,check=True)
        check(cp.stdout == expected and not cp.stderr,"wrong native output for "+kind)
        (folder/(kind+".bin")).write_bytes(cp.stdout)
        print(kind,len(data)//32,"matched",flush=True)
        return dict(object=gen.file_sha(obj),program=gen.file_sha(exe))


def verify(rows,kind,meta,folder):
    inputs, expected = samples(rows)
    check(set(meta) == {"object","program"} and meta["object"] == OBJECTS[kind] and
          len(bytes.fromhex(meta["program"])) == 32,"invalid native build")
    actual = read(folder/(kind+".bin"),8<<20,digest(expected))
    return dict(**meta,driver=digest(program(rows).encode()),inputs=digest(inputs),
                outputs=digest(actual),trials=len(inputs)//32)
