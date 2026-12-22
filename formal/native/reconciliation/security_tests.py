"""Negative controls on selected raw source fragments before pinning.

Run the operational reader, field reader or caller checker on each edited
fragment. The whole-file digest and the unaffected opposite side cannot
mask an ineffective mutation.
"""
from copy import deepcopy

if __package__:
    from . import security_paths as paths
else:
    import security_paths as paths

check = paths.check
SAIL = (
    ("ELUsingAArch32","drop eager argument","IsSecureBelowEL3()","false"),
    ("ELStateUsingAArch32","assertion inverted","assert(known)","assert(not_bool(known))"),
    ("ELStateUsingAArch32K","mode returned","return((true, false))","return((true, true))"),
    ("ELStateUsingAArch32K","unknown result","return((true, false))","return((false, false))"),
    ("HaveAArch32EL","wrong implementation","el == EL0","el == EL2"),
    ("IsSecureBelowEL3","lost generic access","SCR_GEN_read()[NS]","0b0"),
    ("CurrentSecurityState","constant current level","PSTATE.EL","EL3"),
    ("SecurityStateAtEL","reversed concat","SCR_EL3[NSE] @ EffectiveSCR_EL3_NS()",
     "EffectiveSCR_EL3_NS() @ SCR_EL3[NSE]"),
    ("SecurityStateAtEL","realm pattern","0b11 =>","0b10 =>"),
    ("SecurityStateAtEL","wrong root","SS_Root","SS_NonSecure"),
    ("SecurityStateAtEL","omitted enable test","EL2Enabled()","true"),
    ("SecurityStateAtEL","wrong disabled level","EL != EL2","EL != EL1"),
    ("SecurityStateAtEL","wrong NS bank","SCR_EL3[NS]","SCR[NS]"),
    ("HaveRME","missing flag","IsFeatureImplemented(FEAT_RME)","true"),
    ("HaveSecureState","missing repeated flag","HaveRME()","true"),
    ("HaveSecureState","wrong feature","HaveSecureEL2Ext()","HaveRME()"),
    ("EffectiveSCR_EL3_NS","forced NS low","return(0b1)","return(0b0)"),
    ("Unreachable","lost failure","assert(false)","assert(true)"),
    ("SCR_EL3","wrong NSE field","NSE : 62..62","NSE : 61..61"),
    ("SCR","wrong legacy field","NS : 0..0","NS : 1..1"),
    ("ProcState","wrong level width","EL : bits(2)","EL : bits(1)"),
    ("AccessDescriptor","descriptor width","el : bits(2)","el : bits(1)"),
    (paths.CALLER,"source descriptor","TranslationRegime(accdesc.el)","TranslationRegime(PSTATE.EL)"),
)
C = (
    ("ELUsingAArch32","lost below EL3","zIsSecureBelowEL3(UNIT)","true"),
    ("ELStateUsingAArch32","tuple projection","zgaz3468.ztup0","zgaz3468.ztup1"),
    ("ELStateUsingAArch32K","tuple slot","zgsz31064.ztup1 = false","zgsz31064.ztup1 = true"),
    ("ELStateUsingAArch32K","retarget goto","goto cleanup_1619","goto end_block_exception_1621"),
    ("HaveAArch32EL","wrong implementation","zel == zEL0","zel == zEL3"),
    ("IsSecureBelowEL3","early exit","zHaveEL(zEL3)","false"),
    ("CurrentSecurityState","nonlocal store","zgaz3718 = zPSTATE.zEL;","zPSTATE.zEL = zEL3; zgaz3718 = zPSTATE.zEL;"),
    ("CurrentSecurityState","wrong level","zgaz3718 = zPSTATE.zEL;","zgaz3718 = zEL2;"),
    ("CurrentSecurityState","signature","enum zSecurityState zCurrentSecurityState","bool zCurrentSecurityState"),
    ("SecurityStateAtEL","lost repeated call","zHaveSecureEL2Ext(UNIT)","true"),
    ("SecurityStateAtEL","realm tag","UINT64_C(0b11)","UINT64_C(0b10)"),
    ("SecurityStateAtEL","wrong field","z_get_SCR_EL3_Type_NSE","z_get_SCR_EL3_Type_NS"),
    ("SecurityStateAtEL","wrong operand","z_get_SCR_EL3_Type_NSE(zSCR_EL3)","z_get_SCR_EL3_Type_NSE(zSCR)"),
    ("SecurityStateAtEL","shift","zgaz3703 << 1","zgaz3703 << 2"),
    ("SecurityStateAtEL","wrong assertion coordinate","4136.39-4136.40","4136.38-4136.39"),
    ("SecurityStateAtEL","bypass disabled check","sail_assert(zgaz3709,","sail_assert(true,"),
    ("SecurityStateAtEL","wrong disabled level","zEL != zEL2","zEL != zEL1"),
    ("HaveRME","wrong feature","zFEAT_RME","zFEAT_SEL2"),
    ("HaveSecureState","lost RME flag","zHaveRME(UNIT)","true"),
    ("EffectiveSCR_EL3_NS","forced NS low","UINT64_C(0b1)","UINT64_C(0b0)"),
    ("Unreachable","assertion bypass","sail_assert(false,","sail_assert(true,"),
    ("z_get_SCR_EL3_Type_NSE","NSE shift","INT64_C(62)","INT64_C(61)"),
    ("z_get_SCR_EL3_Type_NS","NS width","64 - 1","64 - 2"),
    ("z_get_SCR_Type_NS","legacy offset","INT64_C(0)","INT64_C(2)"),
    (paths.PAIR,"wrong tuple order","bool ztup0;\n  bool ztup1;","bool ztup1;\n  bool ztup0;"),
    ("ProcState","current type","uint64_t zEL;","bool zEL;"),
    ("AccessDescriptor","wrong type","uint64_t zel;","bool zel;"),
    (paths.CALLER,"C descriptor","= zaccdesc.zel;","= zPSTATE.zEL;"),
)


def exercise(src,code,loc,previous,expected):
    rows = []
    for c,edits,parts,side in ((False,SAIL,src,"sail"),(True,C,code,"generated")):
        for key,name,old,new in edits:
            check(old in parts[key] and new!=old,"bad mutation "+name)
            changed = {**parts,key:parts[key].replace(old,new,1)}
            try:
                if key in paths.ROUTINES:
                    value,_ = paths.program(changed,c,loc)
                    same = all(value[k]==expected[side][k] for k in value)
                elif key in (*paths.GETTERS,"SCR","SCR_EL3"):
                    value = paths.layout(changed,c,previous["registers"][side]["enumeration"])
                    same = value==expected[side]["layout"]
                else:
                    paths.decls(src if c else changed,changed if c else code)
                    same = True
            except ValueError:
                outcome = "rejected"
            else:
                check(not same,"ineffective mutation "+str((key,name)))
                outcome = "different"
            rows.append([side,key,name,outcome])
    return rows


def malformed(data):
    names = []
    for k,v in (("el3","unsafe text!"),("el2",["generic","mode64"]),("current",["pstate","root"]),
                ("current",["bad","root","root"]),("current",[]),("layout",{})):
        changed = {**data,"generated":{**data["generated"],k:v}}
        try:
            paths.witness(changed)
        except ValueError:
            names.append([k,str(v)])
        else:
            raise ValueError("accepted malformed tree")
    for k,v in (("legacy",[32,1]),("ns",[0,False]),("nse",[63,2]),("rme",258)):
        changed = deepcopy(data)
        changed["sail"]["layout"][k] = v
        try:
            paths.witness(changed)
        except ValueError:
            names.append([k,str(v)])
        else:
            raise ValueError("accepted malformed layout")
    return names


def offline(files, replay):
    """Reject changes to the package, including a self-consistent rehash."""
    import json
    replay.verify(files)
    targets = ("observations.json","security.json","native.json","AddressRegisters.lean",
               "ArmSecurity.lean","ArmSecurityEffects.lean","ArmSecurityFlow.lean",
               "SecurityTables.lean","SecurityTables.log","manifest.json")
    checks = []
    for key in targets:
        edits = {**files,key:files[key]+b" "}
        try:
            replay.verify(edits)
        except ValueError:
            checks.append(key)
        else:
            raise ValueError("accepted altered file "+key)
    revised = json.loads(files["security.json"])
    revised["generated"]["el3"] = "mode64"
    revised["sail"]["el3"] = "mode64"
    forged = {**files,"security.json":replay.canonical(revised),
              "SecurityTables.lean":paths.witness(revised).encode()}
    del forged["manifest.json"]
    forged["manifest.json"] = replay.canonical(replay.summary(forged))
    try:
        replay.verify(forged)
    except ValueError:
        checks.append("rehash with missing reads")
    else:
        raise ValueError("accepted unissued program and manifest")
    return checks


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    if __package__:
        from . import security_replay as audit
    else:
        import security_replay as audit
    parser = ArgumentParser(description="Check an existing security replay and its negative controls.")
    parser.add_argument("--bundle",type=Path,required=True)
    files = audit.load(parser.parse_args().bundle)
    changes = offline(files,audit)
    print("Rejected",len(changes),"changes to the issued evidence.")
