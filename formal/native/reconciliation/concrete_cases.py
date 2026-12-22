"""Deterministic direct ABI cases. They need not have a decoding witness."""
import struct

from concrete_trace import walk


def make(index,sig,p):
    values = {}
    formals = sig["parameters"]
    for k,_,_,t in formals:
        key = k.removesuffix("__arg")
        if t=="int64_t":
            allowed = sig["finite"][key]
            default = {"VL":128,"esize":32,"datasize":64,"regsize":64,"n":1,"m":2,"a":3,
                       "d":0,"da":0,"dn":0,"regs":1,"nreg":2,"t":4,"t2":5,
                       "v":0,"index":0,"position":0,"offset":0}.get(key,0)
            values[k] = default if default in allowed else min(allowed)
        elif t=="enum zInstrSet":
            values[k] = 1
        elif t=="sail_int":
            values[k] = {"shift_amount":1,"shift_n":1,"shift":1,"regs":1,"esize":32,"datasize":64,
                         "m":2,"d2":1,"d3":2,"d4":3,"s2":2,"msbit":7,"pairs":1,
                         "elements_per_container":1,"containers":1}.get(key,0)
        else:
            values[k] = 0
    if any(k=="elements" and t=="sail_int" for k,_,_,t in formals):
        values["elements"] = max(1,values.get("datasize",64)//max(1,values.get("esize",32)))
    if "_VFMAL_" in sig["name"]:
        values["datasize"] = 32
    if sig["name"].endswith("vector_arithmetic_unary_add_pairwise"):
        values["elements"] = values["datasize"]//(2*values["esize"])
    if sig["name"].endswith("DSB_Op_A_txt"):
        values["option_name"] = 15
    if sig["name"].endswith("system_exceptions_debug_exception"):
        values["target_level"] = 1
    helpers = {i[2] for i in walk(p) if i[0]=="call"}
    mode = int(any(k.startswith("zCheckStreaming") for k in helpers))
    if sig["file"].endswith("instrs32.sail"):
        mode = 2
    if sig["name"].startswith(("execute_LD1RO","execute_FMMLA_Z_ZZZ_D",
            "execute_MOVAZ_MZ4_ZA_D1","execute_MOVA_MZ4_ZA_D1","execute_MOVA_ZA4_Z_D1",
            "execute_TRN1_Z_ZZ_Q","execute_TRN2_Z_ZZ_Q","execute_UZP1_Z_ZZ_Q",
            "execute_UZP2_Z_ZZ_Q","execute_UZP_MZ_ZZ_2Q","execute_UZP_MZ_Z_4Q",
            "execute_ZIP1_Z_ZZ_Q","execute_ZIP2_Z_ZZ_Q","execute_ZIP_MZ_ZZ_2Q",
            "execute_ZIP_MZ_Z_4Q")):
        values["VL"] = 512
        mode |= 8
    return [index,mode,*values.values()]


def encode(case):
    i,mode,*args = case
    return b"".join(struct.pack("<35q",i,mode,probe,*args,*([0]*(32-len(args))))
                    for probe in (0,1))

