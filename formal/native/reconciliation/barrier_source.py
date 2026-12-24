"""Check the source equations used in Barrier.lean and the C runtime leaves."""
import re
from tempfile import TemporaryDirectory
from pathlib import Path

import barrier_project as bp
import execution_edges as edges

check, correspond = edges.check, edges.census.correspond
DOM = ("OuterShareable", "Nonshareable", "InnerShareable", "FullSystem")
ACCESS = ("All", "Reads", "Writes", "All")
BSU = """if (PSTATE.EL == EL0 | PSTATE.EL == EL1) & EL2Enabled() then {
    if HCR_read()[BSU] == 0b11 then { domain = MBReqDomain_FullSystem };
    if HCR_read()[BSU] == 0b10 & domain != MBReqDomain_FullSystem then {
      domain = MBReqDomain_OuterShareable };
    if HCR_read()[BSU] == 0b01 & domain == MBReqDomain_Nonshareable then {
      domain = MBReqDomain_InnerShareable }; () };"""
ABORT = """assert(not_bool((match option_name {
    [bitzero, _, bitzero, bitzero] => true, _ => false }) : bool));"""
XS = """nXS : bool = undefined; if HaveFeatXS() then {
    nXS = (((PSTATE.EL == EL0 | PSTATE.EL == EL1) & not_bool(ELUsingAArch32(EL2)))
      & IsHCRXEL2Enabled()) & HCRX_EL2[FnXS] == 0b1 } else { nXS = false };"""
TXN = """(alias, domain, nXS__arg, types) = {
    nXS : bool = nXS__arg;
    match alias {
      DSBAlias_SSBB => { SpeculativeStoreBypassBarrierToVA() },
      DSBAlias_PSSBB => { SpeculativeStoreBypassBarrierToPA() },
      DSBAlias_DSB => {
        if HaveTME() & TSTATE.depth > 0 then { FailTransaction(TMFailure_ERR, false) };
        if not_bool(nXS) & HaveFeatXS() then {
          nXS = ((PSTATE.EL == EL0 | PSTATE.EL == EL1) & IsHCRXEL2Enabled()) & HCRX_EL2[FnXS] == 0b1
        }; DataSynchronizationBarrier(domain, types, nXS)
      }, _ => { Unreachable() }
    }
}"""


def equations():
    d = "domain : MBReqDomain = undefined;"
    t = "types : MBReqTypes = undefined;"
    choices = ", ".join(f"0b{i:04b} => {{ domain = MBReqDomain_{DOM[i//4]}; "
                        f"types = MBReqTypes_{ACCESS[i%4]} }}" for i in range(1,15) if i%4)
    domains = ", ".join(f"0b{i:02b} => {{ domain = MBReqDomain_{v} }}" for i,v in enumerate(DOM))
    access = ", ".join(f"0b{i:02b} => {{ types = MBReqTypes_{v}"
                       + ("; domain = MBReqDomain_FullSystem" if not i else "") + " }"
                       for i,v in enumerate(ACCESS))
    dsb = "execute_"+bp.A64+"dsb"
    dmb = "execute_"+bp.A64+"dmb"
    out = {dsb: TXN, dmb: "(domain, types) = { DataMemoryBarrier(domain, types) }"}
    for k in ("DMB", "DSB"):
        name = "execute_"+bp.ARM+k+"_Op_A_txt"
        for isa in ("A1","T1"):
            out["decode_"+bp.ARM+k+"_"+isa+"enc_A_txt"] = (
                "option_name = { if ConditionPassed() then { "+name+"(option_name) }; () }")
        out[name] = " ".join(["option_name = {", XS if k == "DSB" else "", d, t,
            "match option_name {", choices, ", _ => {", ABORT if k == "DSB" else "",
            "domain = MBReqDomain_FullSystem; types = MBReqTypes_All } }; let types = types;", BSU,
            ("DataMemoryBarrier(domain, types)" if k == "DMB" else
             "DataSynchronizationBarrier(domain, types, nXS)"), "}"])
    top = d+" match CRm[3 .. 2] { "+domains+" };"
    bottom = "match CRm[1 .. 0] { "+access+" };"
    out[bp.DECODERS[195][1:]] = " ".join(["(opc, CRm) = {",d,t,top[len(d):],bottom,
                                          "let types = types;",dmb+"(domain, types) }"])
    out[bp.DECODERS[197][1:]] = " ".join(["""(opc, CRm) = {
        let nXS : bool = false; alias : DSBAlias = undefined; match CRm {
        0b0000 => { alias = DSBAlias_SSBB }, 0b0100 => { alias = DSBAlias_PSSBB },
        _ => { alias = DSBAlias_DSB } }; let alias = alias;""",top,t,bottom,
        dsb+"(alias, domain, nXS, types) }"])
    out[bp.DECODERS[198][1:]] = " ".join(["""imm2 = {
        if not_bool(HaveFeatXS()) then { throw(Error_Undefined()) };
        let types : MBReqTypes = MBReqTypes_All;
        let nXS : bool = true; let alias : DSBAlias = DSBAlias_DSB;""",d,
        "match imm2 {",domains,"}; let domain = domain;",dsb+"(alias, domain, nXS, types) }"])
    check({"z"+k for k in out} == bp.ABI.keys(), "source coverage")
    out.update({f"SpeculativeStoreBypassBarrierTo{a}": "() = { return() }" for a in ("PA","VA")})
    for sync in (False, True):
        name, args, tag, nxs = (("DataSynchronizationBarrier",", nXS","DSB","nXS") if sync else
                                ("DataMemoryBarrier","","DMB","false"))
        out[name] = ("(domain, types"+args+") = { sail_barrier(Barrier_"+tag+
                     "(struct { domain = domain, types = types, nXS = "+nxs+" })) }")
    return out


def source(full):
    data = {}
    for name, tail in equations().items():
        (raw,) = re.findall(r"^function "+name+r" [^=\n]+ = \{\n.*?^}",full,re.M|re.S)
        # Compare tokens, preserving identifier, number and operator boundaries.
        def tokens(s):
            return re.findall(r"\w+|=>|==|!=|\.\.|\S",s)
        check(tokens(raw) == tokens("function "+name+" "+tail), "different source "+name)
        data[name] = edges.digest(raw.encode())
    for typ, field in (("HCR_Type","BSU : 11..10,"),("HCRX_EL2_Type","FnXS : 3..3,")):
        (body,) = re.findall(r"^bitfield "+typ+r" : bits\(\d+\) =\n  \{([^}]+)\}",full,re.M)
        check(body.count(field) == 1, "changed accessor "+typ)
    for i in range(3):
        check(full.count(f"let EL{i} : bits(2) = 0b{i:02b}\n") == 1, "changed EL constant")
    return data


def runtime(packet):
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        edges.gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        failure = (lib/"sail_failure.c").read_text()
        check(r'''unit sail_assert(bool b, const_sail_string msg)
{
  if (b) return UNIT;
  fprintf(stderr, "Assertion failed: %s\n", msg);
  exit(EXIT_FAILURE);
}''' in failure, "different C failure")
        check("""fbits safe_rshift(const fbits x, const fbits n)
{
  if (n >= 64) {
    return 0ul;
  } else {
    return x >> n;
  }
}""" in (lib/"sail.c").read_text(), "different shift")
        return {name: edges.gen.file_sha(lib/name) for name in
                ("sail_failure.c","sail.c","concurrency_interface/barrier.sail")}


def helpers(control):
    plain = """unit zsail_barrier(struct zBarrier zgsz31) {
        __label__ end_function_1, end_block_exception_2;
        unit zcbz31; zcbz31=UNIT; end_function_1:; return zcbz31;
        end_block_exception_2:; return UNIT; }"""
    out = {"zsail_barrier": plain}
    for sync in (False,True):
        name, args, tag, nxs = (("zDataSynchronizzationBarrier",",bool znXS","DSB","znXS")
            if sync else ("zDataMemoryBarrier","","DMB","false"))
        out[name] = f"""unit {name}(enum zMBReqDomain zdomain,enum zMBReqTypes ztypes{args}) {{
          __label__ end_function_1,end_block_exception_2; unit zcbz31;
          struct zBarrier zgaz31; CREATE(zBarrier)(&zgaz31);
          {{ struct zDxB zghz31; zghz31.zdomain=zdomain; zghz31.znXS={nxs};
             zghz31.ztypes=ztypes; zBarrier_{tag}(&zgaz31,zghz31); }}
          zcbz31=zsail_barrier(zgaz31); KILL(zBarrier)(&zgaz31);
          end_function_1:; return zcbz31; end_block_exception_2:; return UNIT; }}"""
    for ty, field, bits, offset in (("HCR","BSU",2,10),("HCRX_EL2","FnXS",1,3)):
        name = f"z_get_{ty}_Type_{field}"
        out[name] = f"""uint64_t {name}(struct z{ty}_Type zv) {{
            __label__ end_function_1,end_block_exception_2; uint64_t zcbz31;
            uint64_t zgaz31; zgaz31=zv.zbits;
            zcbz31=(safe_rshift(UINT64_MAX,64-{bits}) & (zgaz31 >> INT64_C({offset})));
            end_function_1:; return zcbz31; end_block_exception_2:; return UINT64_C(0xdeadc0de); }}"""
    out["zneq_anyzIEMBReqDomainz5zK"] = """bool zneq_anyzIEMBReqDomainz5zK(
        enum zMBReqDomain zx,enum zMBReqDomain zy) {
        __label__ end_function_1,end_block_exception_2; bool zcbz31; bool zgaz31;
        zgaz31=eq_zMBReqDomain(zx,zy); zcbz31=not(zgaz31);
        end_function_1:; return zcbz31; end_block_exception_2:; return false; }"""
    for ty, init, alt in (("DSBAlias","SSBB","DSB"), ("MBReqDomain","Nonshareable","FullSystem"),
                          ("MBReqTypes","Reads","All")):
        name = "zundefined_"+ty
        out[name] = f"""enum z{ty} {name}(unit zgsz31) {{
          __label__ end_function_1,end_block_exception_2; enum z{ty} zcbz31;
          zcbz31=z{ty}_{init}; end_function_1:; return zcbz31;
          end_block_exception_2:; return z{ty}_{alt}; }}"""
    if control:
        for a in ("PA","VA"):
            name = "zSpeculativeStoreBypassBarrierTo"+a
            out[name] = f"""unit {name}(unit zgsz31) {{
                __label__ cleanup_1,end_cleanup_2,end_function_3,end_block_exception_4;
                unit zcbz31; zcbz31=UNIT; goto cleanup_1; goto end_cleanup_2;
                cleanup_1:; goto end_function_3; end_cleanup_2:; end_function_3:;
                return zcbz31; end_block_exception_4:; return UNIT; }}"""
    return out


def extract(model, control):
    index = edges.census.index(model)
    templates = helpers(control)
    raw = {name: model[index[name]] for name in (*bp.ABI, *templates)}
    for name, body in templates.items():
        correspond(body.encode(),raw[name])
    for i in range(3):
        check(len(re.findall(rb"  (zgsz3\d+) = UINT64_C\(0b"+f"{i:02b}".encode()+
                             rb"\);\n  zEL"+str(i).encode()+rb" = \1;",model)) == 1, "C EL constant")
    for body in [
        "struct zDxB {\n  enum zMBReqDomain zdomain;\n  bool znXS;\n  enum zMBReqTypes ztypes;\n};",
        "static void CREATE(zBarrier)(struct zBarrier *op) {\n  op->kind = Kind_zBarrier_DMB;\n}",
        "static void KILL(zBarrier)(struct zBarrier *op) {\n  {}\n}",
        "static bool EQUAL(zMBReqDomain)(enum zMBReqDomain op1, enum zMBReqDomain op2) {\n  return op1 == op2;\n}",
        *[f"""static void zBarrier_{k}(struct zBarrier *rop, struct zDxB op) {{
  {{}}
  rop->kind = Kind_zBarrier_{k};
  rop->variants.zBarrier_{k} = op;
}}""" for k in ("DMB","DSB")]]:
        check(model.count(body.encode()) == 1, "C data constructor or equality")
    return raw


def compare(fixed, control):
    for name in bp.ABI:
        body = control[name]
        if name == "zexecute_"+bp.A64+"dsb":
            for a in ("PA","VA"):
                call = ("zSpeculativeStoreBypassBarrierTo"+a+"(UNIT)").encode()
                check(body.count(call) == 1, "wrong alias call")
                body = body.replace(call,b"UNIT")
        correspond(fixed[name],body)
