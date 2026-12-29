"""The probe word that returns from zstep_model with a Sail exception still pending.

It runs on both runtimes, with the seeded registers and with zeros, in a build that prints
every Sail throw, and in the emulator, whose main function catches the exception.
"""
from pathlib import Path
import re
import subprocess

import integrated_build as build
import runtime_repair as repair
import semantics_choices as choices
from execution_dimensions import check, read

HERE = Path(__file__).resolve().parent
COUNT = 16000
WORD,SEED,INDEX = "d52fff73","67facd7cff0b4591",9546
SOURCE = {  # quoted Sail source, checked by the driver
    "sysregs.sail":'''    if (Slice(op0, 0, 2) == 0b01 | Slice(op0, 0, 2) == 0b11) & (Slice(crn, 0, 4) == 0b1011 | Slice(crn, 0, 4) == 0b1111) then {
        throw(Error_ImplementationDefined(""))
    };
''',
    "fetch.sail":"        e => throw(e) // Pass through other exceptions\n",
    "elfmain.sail":'''function step_model() = {
  SEE = -1;
  __TopLevel();
  __CycleEnd();
  ()
}
''',
}
CAUGHT = '''    Error_ImplementationDefined(s) => {
      print(concat_str("Unsupported implementation defined behaviour: ", s));
    }
'''
THROWS = ["src/sysregs.sail:934.8-934.46","src/fetch.sail:261.15-261.25","src/fetch.sail:376.13-376.21"]
MESSAGE = "Unsupported implementation defined behaviour: "


def program(model):
    base = choices.driver.source(model).split(b"static unsigned step;")[0]
    start = model.index(b"enum kind_zexception {")
    declared = model[start:model.index(b"\nstatic void CREATE(zexception)",start)]
    kinds = re.findall(r"Kind_z(?:Error_)?(\w+)",declared[:declared.index(b"};")].decode())
    check(len(kinds)==len(set(kinds)) and "ImplementationDefined" in kinds,"exception kinds")
    text = read(HERE/"runtime_replay_pending.c",1<<20).decode()
    text = repair.swap(text,"{KINDS}","{"+",".join(f'"{k}"' for k in kinds)+"}")
    text = repair.swap(text,"{REGS}","{"+", ".join(f"&zR{r}" for r in range(31))+"}")
    check(b"enum kind_zexception {" not in base,"declarations")
    return base+declared+text.encode()


def traced(source):
    """Print each throw location. The generated code assigns it before every Sail throw."""
    old = "  size_t len = strlen(str2);\n  *str1 = (sail_string)realloc(*str1, len + 1);"
    head = "void COPY(sail_string)(sail_string *str1"
    text = repair.swap(source.decode(),old,'  if (str1 == throw_location) fprintf(stderr, "throw %s\\n", str2);\n'+old)
    return repair.swap(text,head,"extern sail_string *throw_location;\n"+head).encode()


def system(l,op1,crn,crm,op2,rt=19):
    """The word of SYS (l 0) or SYSL (l 1)."""
    return 0xd5080000|l<<21|op1<<16|crn<<12|crm<<8|op2<<5|rt


def native(root,gmp,model,obj,original,candidate,folder):
    """folder holds the recorded Sail source."""
    for name,text in SOURCE.items():
        check(read(folder/name,16<<20).decode().count(text)==1,"Sail source "+name)
    check(read(folder/"elfmain.sail",1<<20).decode().count(CAUGHT)==1,"Sail main")
    check(system(1,7,15,15,3)==int(WORD,16),"encoding of the word")
    source,result = program(model),{}
    for name,runtime in (("original",original),("candidate",candidate)):
        exe = repair.link(root/("pending-"+name),gmp,source,obj,runtime)
        scan = repair.output(exe,"scan",str(COUNT)).decode().splitlines()
        trace = repair.link(root/("throw-"+name),gmp,source,obj,runtime|{"sail.c":traced(runtime["sail.c"])})
        cp = subprocess.run([trace,"word",WORD,SEED],capture_output=True,text=True,check=True)
        emulator = repair.link(root/("main-"+name),gmp,build.MAIN,obj,runtime)
        (emulator.parent/"word.bin").write_bytes(int(WORD,16).to_bytes(4,"little"))
        main = subprocess.run([emulator,"-b","0x0,word.bin","-l","5","-v","0x3"],cwd=emulator.parent,
                              capture_output=True,text=True,timeout=60)
        sweep = {}
        for l in (0,1):
            for op1 in range(8):
                for crn in range(16):
                    row = repair.output(exe,"zero",f"{system(l,op1,crn,15,3):08x}").decode().split()
                    if row[3]=="1":
                        sweep.setdefault(row[4],[]).append([l,op1,crn])
        result[name] = dict(scan=scan,zero=repair.output(exe,"zero",WORD).decode().rstrip("\n"),
            seeded=cp.stdout.rstrip("\n"),throws=[x[6:] for x in cp.stderr.splitlines() if x.startswith("throw ")],
            main=dict(status=main.returncode,stdout=main.stdout.splitlines(),stderr=main.stderr.splitlines()),
            sweep=sweep)
    settle(result)
    return result


def settle(result):
    """The conclusions drawn from the output."""
    check(result["original"]==result["candidate"],"the runtimes differ on the pending word")
    row = result["candidate"]
    check(len(row["scan"])==2 and row["scan"][1]==f"scanned {COUNT}","pending words in the scan")
    first = row["scan"][0].split()
    check(first[:6]==[str(INDEX),WORD,SEED,"1","ImplementationDefined",THROWS[-1]] and
          all(row[k].split()[3:]==first[3:] for k in ("zero","seeded")),"pending exception")
    check(row["throws"]==THROWS,"path of the exception")
    main = row["main"]
    check(main["status"]==0 and any(MESSAGE.strip() in x for x in main["stdout"]+main["stderr"]),"Sail main")
    want = [[l,op1,crn] for l in (0,1) for op1 in range(8) for crn in (11,15)]
    check(row["sweep"]=={"ImplementationDefined":want},"neighbouring system instructions")
