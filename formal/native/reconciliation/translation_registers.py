"""Project complete register readers and field getters below the TLB builders.

The recognizers consume complete bodies. Generated register names and runtime
calls are fixed. Local temporaries, checked scratch slots and labels admit
only a bijective renaming within the same compiler name family.
See REGISTER-SOURCE-NOTICES.txt for terms on the source fragments.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

if __package__:
    from . import decode_syntax, regenerated_tokens as census, translation_context as context
else:
    import decode_syntax
    import regenerated_tokens as census
    import translation_context as context

READERS = Path(__file__).resolve().parent/"register_paths"
sys.path.insert(0, str(READERS.parent.parent))
try:
    from core_binding import encoded, run_checker
finally:
    sys.path.pop(0)

MODE_TEMPLATES = census.pin.read(READERS/"modes.json", 1 << 20,
    "aafbca4ffdd526a232f09b7a9678103460eee8e1aa16831bed6648c3181930b8")
LIBRARY = census.pin.read(READERS/"library.json", 1 << 20,
    "0dbeeb86705461f8609184cc039eb897d3c992b13619cfa15570968aa292b209")
MODE_SAIL = tuple(json.loads(MODE_TEMPLATES)["sail"])
MODE_C = tuple(json.loads(MODE_TEMPLATES)["generated"])
RUNTIME_INPUTS = json.loads(LIBRARY)["inputs"]


def mode_paths(code, generated):
    names = MODE_C if generated else MODE_SAIL
    group = encoded({name: code[name] for name in names})
    mode = "generated" if generated else "sail"
    return json.loads(run_checker("reconciliation/register_paths", [mode], [MODE_TEMPLATES, group]))


def runtime(library):
    files = [census.pin.read(library/name, 1 << 20, RUNTIME_INPUTS[name])
             for name in ("sail.c", "sail_failure.c", "sail.h")]
    return json.loads(run_checker("reconciliation/register_paths", ["project"], [LIBRARY, *files]))


check = census.check
BANKS = ("TTBR0", "TTBR1")
LOADS = ("TTBR0_EL1", "TTBR1_EL1", "TTBR0_EL2", "VTTBR_EL2")
WIDE = (*LOADS, "TTBR1_EL2")
CONTROL = ("TCR_EL1", "TCR_EL2")
TYPES = (*BANKS, "HTTBR", *WIDE, "TTBR0_EL3", "VTTBR", "VTCR_EL2", "SCR", "SCR_EL3", "HCR_EL2", *CONTROL)
GETTERS = ([(r, s) for r in CONTROL for s in ("A1", "AS")] +
           [(r, s) for r in WIDE if r != "VTTBR_EL2" for s in ("ASID", "CnP")] +
           [("TTBR0_EL3", "CnP"), ("VTTBR", "VMID"), ("VTTBR_EL2", "VMID"), ("VTCR_EL2", "VS"),
            ("SCR", "NS"), ("SCR_EL3", "EEL2"), ("HCR_EL2", "E2H"), ("HCR_EL2", "TGE")])
REGISTERS = {**{r + b: r for r in BANKS for b in ("_S", "_NS")},
             **{"_" + r: r for r in LOADS},
             **{r: r for r in ("HTTBR", "TTBR1_EL2", "TTBR0_EL3", "VTTBR", "VTCR_EL2", "SCR", "SCR_EL3", "HCR_EL2", *CONTROL)}}
CONSTANTS = {"EL0": "0b00", "EL1": "0b01", "EL2": "0b10", "EL3": "0b11", "VMID_NONE": "0x0000"}
ENUMS = {"VARange": ["VARange_LOWER", "VARange_UPPER"],
         "SecurityState": ["SS_NonSecure", "SS_Root", "SS_Realm", "SS_Secure"]}
EXTRA_FEATURES = {"Have16bitVMID": "FEAT_VMID16", "HaveSecureEL2Ext": "FEAT_SEL2",
                  "HaveVirtHostExt": "FEAT_VHE"}
RANGE = "AArch64_GetVARange"
FEATURE = "HaveCommonNotPrivateTransExt"
IMPLEMENTED = "IsFeatureImplemented"
ORDINAL = "num_of_Feature"
ROUTINES = [r + "_read" for r in (*BANKS, *LOADS)] + [RANGE, FEATURE, IMPLEMENTED, "VMID_read", *EXTRA_FEATURES]
C_FUNCTIONS = ["z" + r for r in (*ROUTINES, ORDINAL, "HaveEL")]


def getter(r, field):
    # The NS getter operates on the output of Mk_SCRType.
    return "z_get_" + ("SCRType" if r == "SCR" else r + "_Type") + "_" + field


C_FUNCTIONS += [getter(r, field) for r, field in GETTERS]
C_FUNCTIONS += list(MODE_C)
MANAGED = {"z" + r + "_read": ["z" + r + "_Type", "lbits", "lbits", "sail_int", "sail_int", "lbits"]
           for r in LOADS}
MANAGED.update({"z_get_" + r + "_Type_" + s: ["lbits", "sail_int", "sail_int", "lbits"]
                for r, s in GETTERS if r in WIDE})
MANAGED["z" + IMPLEMENTED] = ["sail_int"]
MANAGED["zSCR_GEN_read"] = ["lbits", "sail_int", "lbits"]
MANAGED["zVMID_read"] = 2*["lbits", "sail_int", "lbits"] + 2*["zVTTBR_EL2_Type"]
NAMES = {"_VTTBR_EL2": "vbase", "VTCR_EL2": "vctrl",
         "TTBR0_NS": "ns0", "TTBR0_S": "s0", "TTBR1_NS": "ns1", "TTBR1_S": "s1",
         "TCR_EL1": "ctrl1", "TCR_EL2": "ctrl2", "_TTBR0_EL1": "base01", "_TTBR1_EL1": "base11",
         "_TTBR0_EL2": "base02", "TTBR1_EL2": "base12", "TTBR0_EL3": "base03", "HTTBR": "hyp", "VTTBR": "legacy"}
SOURCES = {"TTBR0_read": "bank0", "TTBR1_read": "bank1", "HTTBR": "hyp", "VTTBR": "legacy"}
SITES = tuple(context.LEAF + level for level in context.LEVELS)
CALLERS = tuple("z" + key for key in SITES)
PROOFS = {
    "AddressRegisters": ("maskAt cutExact inserted spanExact loopPrefix updateExact subrangeExact "
                         "toLargeExact rangeExact updateValue extractValue banked hyp bankField hypField "
                         "atBit enableExact hostExact lowVmid vmidExact fields narrow switches order hostOrder vmidOrder exactFields reduce "
                         "sequence frame trace historic", "33323333233333333323333112322232"),
    "RegisterTables": ("sourceOk targetOk featureCode wrongOffset wrongBank wrongWidth wrongVmid "
                        "decoded paired crossRevision", "1111111332"),
}


def tokens(text, c):
    if c:
        return [t.decode("ascii") for t in census.lex(text.encode())]
    check("__placeholder" not in text, "unexpected token")
    return decode_syntax.Reader(text.replace("?", " __placeholder "), False).tokens[:-1]


def recognize(spec, body, c):
    left, right = tokens(spec, c), tokens(body, c)
    check(len(left) == len(right), "unexpected statement or operand")
    bound, used = {}, set()
    for want, got in zip(left, right, strict=True):
        name = census.NAME.fullmatch(want.encode()) if c else None
        if name:
            actual = census.NAME.fullmatch(got.encode())
            check(actual and actual[1] == name[1], "wrong generated name family " + got)
            if want not in bound:
                check(got not in used, "captured label or temporary " + got)
                used.add(got)
        elif re.fullmatch(r"n[A-Z]\w*", want):
            check(re.fullmatch(r"(?:0|[1-9][0-9]?)", got), "invalid index " + got)
            got = int(got)
        elif re.fullmatch(r"v[A-Z]\w*", want):
            check(re.fullmatch(r"[A-Za-z_]\w*", got), "bad register operand")
        else:
            check(want == got, "expected " + want + ", found " + got)
            continue
        check(bound.setdefault(want, got) == got, "inconsistent binding of " + want)
    return bound


def names(raw, c):
    clause = r"enum zFeature\s*\{(.*?)\};" if c else r"enum Feature\s*=\s*\{(.*?)\}"
    part = re.fullmatch(clause, raw, re.S)
    check(part, "missing Feature enumerators")
    items = [s.strip() for s in part[1].split(",")]
    prefix = "z" if c else ""
    check(len(items) == len(set(items)) == 258 and
          all(re.fullmatch(prefix + r"FEAT_[A-Za-z0-9_]+", s) for s in items),
          "wrong feature order or spelling")
    return [s.removeprefix(prefix) for s in items]


def bitfields(raw, name):
    suffix = "" if name == "SCRType" else "_Type"
    sig = r"bitfield " + name + suffix + r"\s*:\s*bits\(([0-9]+)\)\s*=\s*\{([^{}]*)\}"
    part = re.fullmatch(sig, raw, re.S)
    check(part and int(part[1]) == (128 if name in WIDE else 32 if name == "SCR" else 64), "wrong layout " + name)
    entries = {}
    for item in part[2].split(","):
        field, sep, value = item.partition(":")
        key = field.strip()
        check(sep and re.fullmatch(r"[A-Za-z_]\w*", key) and key not in entries, "duplicate or invalid field")
        value = value.strip()
        if name in BANKS and key == "IRGN":
            check(value == ("(0..0 @ 6..6)" if name == "TTBR0" else "(6..6 @ 0..0)"), "unexpected split field")
            entries[key] = None
            continue
        if name == "SCRType":
            check(re.fullmatch("[0-9]+", value), "invalid generic SCR field")
            value = value+".."+value
        bounds = re.fullmatch(r"([0-9]+)\.\.([0-9]+)", value)
        check(bounds, "unsupported field " + key)
        hi, lo = map(int, bounds.groups())
        check(lo <= hi < int(part[1]), "outside field " + key)
        entries[key] = [lo, hi-lo+1]
    return entries


def bank(v, c):
    def slot(key):
        name = v[key]
        check(not c or name.startswith("z"), "bad register prefix")
        return NAMES[name[1:] if c else name]
    return [slot("vPlain"), slot("vSecure")]


def load(v, c):
    def name(key):
        x = v[key]
        check(not c or x.startswith("z"), "bad register prefix")
        return x[1:] if c else x
    return [NAMES[name("vBase")], SOURCES[name("vFeed")], v["nShift"], v["nWidth"], v["nLow"], v["nHigh"]]


def source(code):
    constants(code, False)
    mode_paths(code, False)
    recognize("function HaveEL(el) = true", code["HaveEL"], False)
    for key, feature in EXTRA_FEATURES.items():
        recognize("function "+key+" () = {return(IsFeatureImplemented("+feature+"))}", code[key], False)
    recognize(VMID_SAIL, code["VMID_read"], False)
    banks, loads = [], []
    for r in BANKS:
        spec = """function X_read () = {
          r : X_Type = undefined;
          if ELUsingAArch32(EL3) & CurrentSecurityState() == SS_Secure then { r = vSecure }
          else { r = vPlain };
          return(r)
        }""".replace("X_", r + "_")
        banks.append(bank(recognize(spec, code[r + "_read"], False), False))
    for r in LOADS:
        spec = """function X_read () = {
          r : X_Type = vBase;
          r.bits[nHigh .. nLow] = Slice(FEED.bits, nShift, nWidth);
          return(r)
        }""".replace("X_", r + "_").replace("FEED", "vFeed" if r.endswith("EL2") else "vFeed()")
        loads.append(load(recognize(spec, code[r + "_read"], False), False))
    bit = recognize("""function AArch64_GetVARange va = {
      if [va[nBit]] == 0b0 then { return(VARange_LOWER) } else { return(VARange_UPPER) }
    }""", code[RANGE], False)["nBit"]
    recognize("""function HaveCommonNotPrivateTransExt () = {
      return(IsFeatureImplemented(FEAT_TTCNP))
    }""", code[FEATURE], False)
    recognize("""function IsFeatureImplemented feat = {
      return(FeatureImpl[num_of_Feature(feat)])
    }""", code[IMPLEMENTED], False)
    fields = {r: bitfields(code[r + "_Type"], r) for r in TYPES}
    fields["SCRType"] = bitfields(code["SCRType"], "SCRType")
    for reg, ty in REGISTERS.items():
        recognize("register " + reg + " : " + ty + "_Type", code["register " + reg], False)
    recognize("register FeatureImpl : vector(259, bool)", code["register FeatureImpl"], False)
    enumeration = names(code["Feature"], False)
    return dict(banks=banks, loads=loads, getters=[fields["SCRType" if r == "SCR" else r][s] for r, s in GETTERS],
                rangeBit=bit, enumeration=enumeration, **feature_indices(enumeration))

CLEAN = """
  goto cleanup_1; goto end_cleanup_1;
  cleanup_1: ; goto end_function_1;
  end_cleanup_1: ; end_function_1: ;
"""

BANK = """
struct zX_Type zX_read(unit zgsz31) {
  __label__ cleanup_1, end_cleanup_1, end_function_1, end_block_exception_1;
  struct zX_Type zghz31;
  { struct zX_Type zghz32;
    zghz32.zbits = UINT64_C(0x0000000000000000);
    zghz31 = zghz32; }
  { bool zgaz31;
    { bool zgaz32;
      zgaz32 = zELUsingAArch32(zEL3);
      bool zgsz32;
      if (zgaz32) {
        enum zSecurityState zgaz33;
        zgaz33 = zCurrentSecurityState(UNIT);
        zgsz32 = eq_zSecurityState(zgaz33, zSS_Secure);
      } else { zgsz32 = false; }
      zgaz31 = zgsz32;
    }
    unit zgsz33;
    if (zgaz31) { zghz31 = vSecure; zgsz33 = UNIT; }
    else { zghz31 = vPlain; zgsz33 = UNIT; }
  }
""" + CLEAN + """
  return zghz31;
  end_block_exception_1: ;
  struct zX_Type zcbz31 = { .zbits = UINT64_C(0xdeadc0de) };
  return zcbz31;
}
"""

MERGE = """
void zX_read(struct zX_Type *zcbz31, unit zgsz31) {
  __label__ cleanup_1, end_cleanup_1, end_function_1, end_block_exception_1, end_function_2;
  RECREATE(zX_Type)(&zghz31);
  COPY(zX_Type)(&zghz31, vBase);
  { RECREATE(lbits)(&zghz32);
    { RECREATE(lbits)(&zghz33);
      COPY(lbits)(&zghz33, zghz31.zbits);
      uint64_t zgaz31;
      { uint64_t zgaz32;
        FEED
        zgaz31 = (safe_rshift(UINT64_MAX, 64 - nWidth) & (zgaz32 >> INT64_C(nShift)));
      }
      { RECREATE(sail_int)(&zghz34);
        CONVERT_OF(sail_int, mach_int)(&zghz34, INT64_C(nHigh));
        RECREATE(sail_int)(&zghz35);
        CONVERT_OF(sail_int, mach_int)(&zghz35, INT64_C(nLow));
        RECREATE(lbits)(&zghz36);
        CONVERT_OF(lbits, fbits)(&zghz36, zgaz31, UINT64_C(nWidth), true);
        vector_update_subrange_lbits(&zghz32, zghz33, zghz34, zghz35, zghz36);
      }
    }
    COPY(lbits)(&((&zghz31)->zbits), zghz32);
    unit zgsz32;
    zgsz32 = UNIT;
  }
  COPY(zX_Type)((*(&zcbz31)), zghz31);
""" + CLEAN + """
  goto end_function_2;
  end_block_exception_1: ; goto end_function_2;
  end_function_2: ;
}
"""

LEGACY = """{ struct zY_Type zghz37;
              zghz37 = vFeed(UNIT);
              zgaz32 = zghz37.zbits; }"""

GETTER = """
uint64_t z_get_X_Type_FIELD(struct zX_Type zv) {
  __label__ end_function_1, end_block_exception_1;
  uint64_t zcbz31;
  BODY
  end_function_1: ; return zcbz31;
  end_block_exception_1: ; return UINT64_C(0xdeadc0de);
}
"""

SMALL = """
  uint64_t zgaz31;
  zgaz31 = zv.zbits;
  zcbz31 = (safe_rshift(UINT64_MAX, 64 - nWidth) & (zgaz31 >> INT64_C(nLow)));
"""

BIG = """
  RECREATE(lbits)(&zghz31);
  COPY(lbits)(&zghz31, zv.zbits);
  { RECREATE(sail_int)(&zghz32);
    CONVERT_OF(sail_int, mach_int)(&zghz32, INT64_C(nHigh));
    RECREATE(sail_int)(&zghz33);
    CONVERT_OF(sail_int, mach_int)(&zghz33, INT64_C(nLow));
    RECREATE(lbits)(&zghz34);
    vector_subrange_lbits(&zghz34, zghz31, zghz32, zghz33);
    zcbz31 = CONVERT_OF(fbits, lbits)(zghz34, true);
  }
"""

VA = """
enum zVARange zAArch64_GetVARange(uint64_t zva) {
  __label__ end_function_1, end_block_exception_1;
  enum zVARange zcbz31;
  bool zgaz31;
  { uint64_t zgaz32;
    { fbits zgaz33;
      zgaz33 = (UINT64_C(1) & (zva >> INT64_C(nBit)));
      zgaz32 = UINT64_C(0b0);
      zgaz32 = update_fbits(zgaz32, INT64_C(0), zgaz33);
    }
    zgaz31 = (zgaz32 == UINT64_C(0b0));
  }
  if (zgaz31) {
    __label__ cleanup_1, end_cleanup_1;
    zcbz31 = zVARange_LOWER;
    goto cleanup_1; goto end_cleanup_1;
    cleanup_1: ; goto end_function_1;
    end_cleanup_1: ;
  } else {
    __label__ cleanup_2, end_cleanup_2;
    zcbz31 = zVARange_UPPER;
    goto cleanup_2; goto end_cleanup_2;
    cleanup_2: ; goto end_function_1;
    end_cleanup_2: ;
  }
  end_function_1: ; return zcbz31;
  end_block_exception_1: ; return zVARange_LOWER;
}
"""

FLAG = """
bool zHaveCommonNotPrivateTransExt(unit zgsz31) {
  __label__ cleanup_1, end_cleanup_1, end_function_1, end_block_exception_1;
  bool zcbz31;
  zcbz31 = zIsFeatureImplemented(zFEAT_TTCNP);
""" + CLEAN + """
  return zcbz31;
  end_block_exception_1: ; return false;
}
"""

LOOKUP = """
bool zIsFeatureImplemented(enum zFeature zfeat) {
  __label__ cleanup_1, end_cleanup_1, end_function_1, end_block_exception_1;
  bool zcbz31;
  { int64_t zgaz31;
    zgaz31 = znum_of_Feature(zfeat);
    { RECREATE(sail_int)(&zghz31);
      CONVERT_OF(sail_int, mach_int)(&zghz31, zgaz31);
      zcbz31 = vector_access_zz5vecz8z5boolz9(zFeatureImpl, zghz31);
    }
  }
""" + CLEAN + """
  return zcbz31;
  end_block_exception_1: ; return false;
}
"""


def ordinal(items):
    cases = ", ".join(f"case_{i}" for i in range(len(items)))
    # Sail 0.19 emits an exhaustive last arm without a guard. All calls
    # in the projection supply members of the checked feature enum.
    def guard(i, name):
        return "" if i+1 == len(items) else f"if ((z{name} != zargz3)) goto case_{i};"

    arms = "".join(f"""
      {{ {guard(i, name)}
        zcbz31 = INT64_C({i});
        goto finish_match_1;
      }}
      case_{i}: ;
    """ for i, name in enumerate(items))
    return """int64_t znum_of_Feature(enum zFeature zargz3) {
      __label__ """ + cases + """, finish_match_1, end_function_1, end_block_exception_1;
      int64_t zcbz31;
    """ + arms + """
      finish_match_1: ; end_function_1: ; return zcbz31;
      end_block_exception_1: ; return INT64_C(0xdeadc0de);
    }"""



VMID_SAIL = """
function VMID_read () = {
    if EL2Enabled() then {
        if not_bool(ELUsingAArch32(EL2)) then {
            if Have16bitVMID() & VTCR_EL2[VS] == 0b1 then {
                return(VTTBR_EL2_read()[VMID])
            } else {
                return(ZeroExtend(VTTBR_EL2_read()[VMID][7 .. 0], 16))
            }
        } else {
            return(ZeroExtend(VTTBR[VMID], 16))
        }
    } else if HaveEL(EL2) & HaveSecureEL2Ext() then {
        return(Zeros(16))
    } else {
        return(VMID_NONE)
    }
}
"""

HAVE_EL = """
bool zHaveEL(uint64_t zel) {
  __label__ end_function_1, end_block_exception_1;
  bool zcbz31;
  zcbz31 = true;
  end_function_1: ; return zcbz31;
  end_block_exception_1: ; return false;
}
"""

VMID_C = """
uint64_t zVMID_read(unit zgsz31) {
  __label__ end_function_1, end_block_exception_1;
  uint64_t zcbz31;
  bool zgaz31;
  zgaz31 = zEL2Enabled(UNIT);
  if (zgaz31) {
    bool zgaz33;
    { bool zgaz32;
      zgaz32 = zELUsingAArch32(zEL2);
      zgaz33 = not(zgaz32);
    }
    if (zgaz33) {
      bool zgaz36;
      { bool zgaz35;
        zgaz35 = zHave16bitVMID(UNIT);
        bool zgsz33;
        if (zgaz35) {
          uint64_t zgaz34;
          zgaz34 = z_get_VTCR_EL2_Type_VS(zVTCR_EL2);
          zgsz33 = (zgaz34 == UINT64_C(0b1));
        } else { zgsz33 = false; }
        zgaz36 = zgsz33;
      }
      if (zgaz36) {
        __label__ cleanup_1, end_cleanup_1;
        uint64_t zgaz37;
        {
          RECREATE(zVTTBR_EL2_Type)(&zghz38);
          zVTTBR_EL2_read(&zghz38, UNIT);
          zgaz37 = z_get_VTTBR_EL2_Type_VMID(zghz38);
        }
        zcbz31 = zgaz37;
        CLEAN1
      } else {
        __label__ cleanup_2, end_cleanup_2;
        uint64_t zgaz310;
        { uint64_t zgaz39;
          { uint64_t zgaz38;
            { RECREATE(zVTTBR_EL2_Type)(&zghz37);
              zVTTBR_EL2_read(&zghz37, UNIT);
              zgaz38 = z_get_VTTBR_EL2_Type_VMID(zghz37);
            }
            zgaz39 = (safe_rshift(UINT64_MAX, 64 - 8) & (zgaz38 >> INT64_C(0)));
          }
          { RECREATE(lbits)(&zghz34);
            CONVERT_OF(lbits, fbits)(&zghz34, zgaz39, UINT64_C(8), true);
            RECREATE(sail_int)(&zghz35);
            CONVERT_OF(sail_int, mach_int)(&zghz35, INT64_C(16));
            RECREATE(lbits)(&zghz36);
            zero_extend(&zghz36, zghz34, zghz35);
            zgaz310 = CONVERT_OF(fbits, lbits)(zghz36, true);
          }
        }
        zcbz31 = zgaz310;
        CLEAN2
      }
    } else {
      __label__ cleanup_3, end_cleanup_3;
      uint64_t zgaz312;
      { uint64_t zgaz311;
        zgaz311 = z_get_VTTBR_Type_VMID(zVTTBR);
        { RECREATE(lbits)(&zghz31);
          CONVERT_OF(lbits, fbits)(&zghz31, zgaz311, UINT64_C(8), true);
          RECREATE(sail_int)(&zghz32);
          CONVERT_OF(sail_int, mach_int)(&zghz32, INT64_C(16));
          RECREATE(lbits)(&zghz33);
          zero_extend(&zghz33, zghz31, zghz32);
          zgaz312 = CONVERT_OF(fbits, lbits)(zghz33, true);
        }
      }
      zcbz31 = zgaz312;
      CLEAN3
    }
  } else {
    bool zgaz314;
    { bool zgaz313;
      zgaz313 = zHaveEL(zEL2);
      bool zgsz32;
      if (zgaz313) { zgsz32 = zHaveSecureEL2Ext(UNIT); } else { zgsz32 = false; }
      zgaz314 = zgsz32;
    }
    if (zgaz314) {
      __label__ cleanup_4, end_cleanup_4;
      zcbz31 = UINT64_C(0x0000);
      CLEAN4
    } else {
      __label__ cleanup_5, end_cleanup_5;
      zcbz31 = zVMID_NONE;
      CLEAN5
    }
  }
  end_function_1: ; return zcbz31;
  end_block_exception_1: ; return UINT64_C(0xdeadc0de);
}
"""
for i in range(1, 6):
    VMID_C = VMID_C.replace("CLEAN"+str(i), CLEAN.split("end_function_1:")[0].replace("cleanup_1", "cleanup_"+str(i)))


def constants(code, c):
    for name, values in ENUMS.items():
        if c:
            body = "enum z" + name + " { " + ", ".join("z"+v for v in values) + " };"
        else:
            body = "enum " + name + " = { " + ", ".join(values) + " }"
        recognize(body, code[name], c)
    for key, literal in CONSTANTS.items():
        if not c:
            expression = "bits(16) = Zeros(16)" if key == "VMID_NONE" else "bits(2) = "+literal
            recognize("let "+key+" : "+expression, code[key], c)
        else:
            body = code[key]
            idx, = re.findall(r"create_letbind_(\d+)\(", body)
            label, = re.findall(r"let_end_(\d+):", body)
            recognize(f"""uint64_t z{key};
            static void create_letbind_{idx}(void) {{
              uint64_t zgsz31;
              zgsz31 = UINT64_C({literal});
              z{key} = zgsz31;
              let_end_{label}: ;
            }}
            static void kill_letbind_{idx}(void) {{}}""", body, c)


def feature_indices(enumeration):
    return {key: enumeration.index(feature) for key, feature in
            (("feature", "FEAT_TTCNP"), ("vmid16", "FEAT_VMID16"), ("sel2", "FEAT_SEL2"),
             ("vhe", "FEAT_VHE"), *((f"f{i}", f"FEAT_AA64EL{i}") for i in range(4)))}


def generated(code):
    banks, loads, getters = [], [], []
    slots = {}

    def run(name, body):
        found = recognize(body, code[name], True)
        if name in MANAGED:
            slots[name] = [found["zghz3" + str(i+1)] for i in range(len(MANAGED[name]))]
        return found

    constants(code, True)
    slots["zSCR_GEN_read"] = mode_paths(code, True)
    run("zHaveEL", HAVE_EL)
    run("zVMID_read", VMID_C)
    for key, feature in EXTRA_FEATURES.items():
        run("z"+key, FLAG.replace(FEATURE, key).replace("FEAT_TTCNP", feature))
    for r in BANKS:
        banks.append(bank(run("z" + r + "_read", BANK.replace("X_", r + "_")), True))
    for r in LOADS:
        feed = "zgaz32 = vFeed.zbits;" if r.endswith("EL2") else LEGACY.replace("Y_", r[:5] + "_")
        template = MERGE.replace("X_", r + "_").replace("FEED", feed)
        loads.append(load(run("z" + r + "_read", template), True))
    for r, key in GETTERS:
        body = BIG if r in WIDE else SMALL
        template = GETTER.replace("X_", r + "_").replace("FIELD", key).replace("BODY", body)
        if r == "SCR":
            template = template.replace("SCR_Type", "SCRType")
        result = run(getter(r, key), template)
        low = result["nLow"]
        getters.append([low, result["nHigh"]-low+1 if r in WIDE else result["nWidth"]])
    bit = run("z" + RANGE, VA)["nBit"]
    run("z" + FEATURE, FLAG)
    run("z" + IMPLEMENTED, LOOKUP)
    enumeration = names(code["Feature"], True)
    run("z" + ORDINAL, ordinal(enumeration))
    return dict(banks=banks, loads=loads, getters=getters, rangeBit=bit,
                enumeration=enumeration, **feature_indices(enumeration)), slots


def exact(text, pattern):
    found = re.findall("^" + pattern + "$", text, re.M)
    check(len(found) == 1, "missing or ambiguous declaration " + pattern[:65])
    return found[0]


def sail_parts(text, impdefs):
    out = {"Feature": exact(text, r"enum Feature = \{[^{}]+\}")}
    out["HaveEL"] = exact(impdefs, "function HaveEL.+")
    for key in CONSTANTS:
        out[key] = exact(text, "let "+key+" : .+")
    for key in ENUMS:
        out[key] = exact(text, "enum "+key+" = .+")
    out["SCRType"] = exact(text, r"bitfield SCRType\s*:[^{}]+\{[^{}]+\}")
    for name in ROUTINES + list(SITES) + list(MODE_SAIL):
        out[name] = exact(text, r"function " + name + r" [\s\S]*?^\}")
    for reg in TYPES:
        out[reg + "_Type"] = exact(text, r"bitfield " + reg + r"_Type\s*:[^{}]+\{[^{}]+\}")
    for reg in (*REGISTERS, "FeatureImpl"):
        out["register " + reg] = exact(text, "register " + reg + " : .+")
    return out


def auxiliary():
    required = {
        "type SCRType": "struct zSCRType {uint64_t zbits;};",
        "storage": "zz5vecz8z5boolz9 zFeatureImpl;",
        "storage type": """struct zz5vecz8z5boolz9 {
  size_t len;
  bool *data;
};
typedef struct zz5vecz8z5boolz9 zz5vecz8z5boolz9;""",
        "vector": """static bool vector_access_zz5vecz8z5boolz9(zz5vecz8z5boolz9 op, sail_int n) {
          int m = sail_int_get_ui(n); return op.data[m];
        }""",
    }
    for ty in ("zSecurityState", "zVARange"):
        required["eq_" + ty] = f"static bool EQUAL({ty})(enum {ty} op1, enum {ty} op2) {{ return op1 == op2; }}"
    for reg, ty in REGISTERS.items():
        required["register " + reg] = f"struct z{ty}_Type z{reg};"
    for r in TYPES:
        bits = "lbits" if r in WIDE else "uint64_t"
        ty = "z" + r + "_Type"
        required["type " + r] = f"struct {ty} {{{bits} zbits;}};"
        if r in LOADS:
            required["copy " + r] = f"""static void COPY({ty})(struct {ty} *rop, const struct {ty} op) {{
              COPY(lbits)(&rop->zbits, op.zbits);
            }}"""
            for op in ("CREATE", "RECREATE", "KILL"):
                required[op + " " + r] = f"static void {op}({ty})(struct {ty} *op) {{{op}(lbits)(&op->zbits);}}"
    return required


def c_parts(model):
    spans = census.index(model)
    out = {name: model[spans[name]].decode() for name in (*C_FUNCTIONS, *("z"+n for n in SITES))}
    head = model[:max(spans["z" + s].stop for s in SITES)].decode()
    out["Feature"] = exact(head, r"enum zFeature \{[^{}]+\};")
    for key in CONSTANTS:
        out[key] = exact(head, "uint64_t z"+key+r";\s*static void create_letbind_\d+\(void\) \{[^{}]+\}"
                        r"\s*static void kill_letbind_\d+\(void\) \{[^{}]*\}")
    for key in ENUMS:
        out[key] = exact(head, "enum z"+key+r" \{[^{}]+\};")
    # Match anchored definitions and declarations in the generated preamble.
    # Start and end within one simple definition to exclude hidden operations.
    for key, expected in auxiliary().items():
        if expected.startswith("static"):
            body = re.escape(expected.split("{", 1)[0]) + r"\{[^{}]+\}"
            out[key] = exact(head, body)
        else:
            out[key] = exact(head, re.escape(expected))
    for name in (*MANAGED, *CALLERS):
        span = spans[name]
        pre = model[span.start-4096:span.start].decode()
        post = model[span.stop:span.stop+4096].decode()
        match = re.search(r"^void startup_" + name + r"\(void\)\s*\{[^{}]*\}\s*\Z", pre, re.M)
        check(match, "missing startup " + name)
        definitions = pre[:match.start()].rstrip().split("\n\n")[-1]
        out["globals " + name] = definitions
        out["startup " + name] = match[0].strip()
        match = re.match(r"\s*void finish_" + name + r"\(void\)\s*\{[^{}]*\}", post)
        check(match, "missing cleanup " + name)
        out["finish " + name] = match[0].strip()
    return out


def setup(code, slots):
    check(slots.keys() == MANAGED.keys(), "unaccounted scratch")
    for key, expected in auxiliary().items():
        check(tokens(expected, True) == tokens(code[key], True), "wrong generated helper " + key)
    occupied = set()
    for name in (*CALLERS, *C_FUNCTIONS):
        cells = set(re.findall(r"\bzghz3[0-9]+\b", code[name]))
        check(not occupied & cells, "overlapping generated storage in " + name)
        occupied.update(cells)
    for name in (*MANAGED, *CALLERS):
        if name in MANAGED:
            words = list(zip(MANAGED[name], slots[name], strict=True))
        else:
            # The builders pass scratch cells as the return pointers of
            # all seven TTBR reader calls. Every cell must be distinct,
            # have the required lifetime, and have the correct static type.
            words = re.findall(r"(?:struct )?(\w+) (zghz3[0-9]+);", code["globals " + name])
            creates = re.findall(r"RECREATE\((\w+)\)\(&(zghz3[0-9]+)\);", code[name])
            check(words and words[0][0] == "zTLBContext" and sorted(words) == sorted(creates)
                  and len(set(cell for ty, cell in words)) == len(words), "wrong caller allocations " + name)
            slots[name] = [cell for ty, cell in words]
        definitions = "".join(("struct " if ty.startswith("z") else "") + ty + " " + cell + ";"
                              for ty, cell in words)
        if name in ("zTTBR0_EL1_read", "zTTBR1_EL1_read"):
            ty = "struct " + name[:6] + "_Type"
            local, = re.findall(ty + r" (zghz3[0-9]+);", code[name])
            definitions += ty + " " + local + ";"
        if name == "zSCR_GEN_read":
            local, = re.findall(r"struct zSCRType (zghz3[0-9]+);", code[name])
            definitions = "struct zSCRType "+local+";"+definitions
        start = "".join("CREATE(" + ty + ")(&" + cell + ");" for ty, cell in words)
        end = "".join("KILL(" + ty + ")(&" + cell + ");" for ty, cell in reversed(words))
        for label, expected in (("globals", definitions), ("startup", "void startup_" + name + "(void){" + start + "}"),
                                ("finish", "void finish_" + name + "(void){" + end + "}")):
            check(tokens(expected, True) == tokens(code[label+" "+name], True),
                  "wrong scratch " + label + " for " + name)


def compiled(code):
    observations, slots = generated(code)
    setup(code, slots)
    return observations, slots


def hashes(parts):
    return {k: sha256(text.encode()).hexdigest() for k, text in parts.items()}

SITES_EXPECTED = {
    context.LEAF+"3": ["TTBR0_EL3.CnP"],
    context.LEAF+"2": ["TTBR0_EL2.CnP"],
    context.LEAF+"20": ["TCR_EL2.A1", "TTBR0_EL2.ASID", "TTBR1_EL2.ASID", "TCR_EL2.AS",
                        "TTBR0_EL2.CnP", "TTBR1_EL2.CnP"],
    context.LEAF+"10": ["TCR_EL1.A1", "TTBR0_EL1.ASID", "TTBR1_EL1.ASID", "TCR_EL1.AS",
                        "TTBR0_EL1.CnP", "TTBR1_EL1.CnP"],
}


def caller_fields(src, code, slots):
    result = {}
    for key in SITES:
        uses = re.findall(r"\b(TTBR[01]_EL[123]|TCR_EL[12])(_read\(\))?\[(ASID|CnP|A1|AS)\]", src[key])
        check(all(bool(called) == (reg in LOADS) for reg, called, field in uses),
              "direct access to a composite register")
        ids = [reg+"."+field for reg, _, field in uses]
        check(ids == SITES_EXPECTED[key], "different Sail field sites")
        name = "z" + key
        actual = []
        cells = slots[name]
        body = " ".join(tokens(code[name], True))
        if key == context.LEAF+"10":
            check(src[key].count("tlbcontext.vmid = VMID_read();") == 1 and
                  body.count(cells[0]+" . zvmid = zVMID_read ( UNIT ) ;") == 1, "wrong VMID call site")
        for found in re.finditer(r"\bz_get_(\w+)_Type_(\w+) \( (\w+) \)", body):
            reg, field, arg = found.groups()
            actual.append(reg+"."+field)
            if reg in LOADS:
                check(arg in cells[1:], "wrong getter destination")
                before = ("RECREATE(z" + reg + "_Type)(&" + arg + "); z" + reg + "_read(&" + arg + ",UNIT); " +
                          cells[0] + ".z" + field.lower() + " =")
                check(body[:found.start()].endswith(" ".join(tokens(before, True))+" "),
                      "reader does not feed this field getter")
            else:
                check(arg == "z"+reg, "wrong direct field source")
        check(ids == actual, "different C field sites")
        result[key] = ids
    return result


def mutations():
    return [
        (False, "host mode level", "ELIsInHost", "ELUsingAArch32(EL2)", "ELUsingAArch32(EL3)"),
        (False, "host mode conjunction", "ELIsInHost", "E2H] @", "TGE] @"),
        (False, "secure enable", "IsSecureEL2Enabled", "ELUsingAArch32(EL3)", "ELUsingAArch32(EL2)"),
        (False, "SCR NS", "SCRType", "NS : 0", "NS : 1"),
        (False, "SCR read", "EL2Enabled", "SCR_GEN_read()", "SCR_EL3"),
        (False, "VMID init", "VMID_NONE", "Zeros(16)", "Ones(16)"),
        (False, "VMID bits", "VTTBR_Type", "55..48", "56..49"),
        (False, "VMID branch", "VMID_read", "Have16bitVMID()", "HaveSecureEL2Ext()"),
        (False, "VMID legacy", "VTTBR_EL2_read", "VTTBR.bits", "HTTBR.bits"),
        (False, "EL2 availability", "HaveEL", "true", "false"),
        (False, "secure bank", "TTBR0_read", "r = TTBR0_S", "r = TTBR0_NS"),
        (False, "bank guard", "TTBR1_read", "SS_Secure", "SS_NonSecure"),
        (False, "base register", "TTBR0_EL2_read", "= _TTBR0_EL2", "= _TTBR0_EL1"),
        (False, "legacy bank", "TTBR0_EL1_read", "TTBR0_read()", "TTBR1_read()"),
        (False, "slice width", "TTBR1_EL1_read", ", 0, 64", ", 0, 63"),
        (False, "HTTBR endpoint", "TTBR0_EL2_read", "47 .. 1", "48 .. 1"),
        (False, "ASID width", "TTBR1_EL2_Type", "63..48", "55..48"),
        (False, "CnP offset", "TTBR0_EL3_Type", "0..0", "1..1"),
        (False, "TCR selector", "TCR_EL1_Type", "22..22", "21..21"),
        (False, "range test", RANGE, "va[55]", "va[54]"),
        (False, "feature", FEATURE, "FEAT_TTCNP", "FEAT_UAO"),
        (False, "register write", "TTBR1_EL1_read", "return(r)", "_TTBR1_EL1 = r; return(r)"),
        (True, "EL2 constant", "EL2", "UINT64_C(0b10)", "UINT64_C(0b11)"),
        (True, "EL0 host getter", "zELIsInHost", "z_get_HCR_EL2_Type_TGE", "z_get_HCR_EL2_Type_E2H"),
        (True, "EL2 host guard", "zELIsInHost", "zEL2Enabled(UNIT)", "zHaveVirtHostExt(UNIT)"),
        (True, "EL2 secure guard", "zEL2Enabled", "zIsSecureEL2Enabled(UNIT)", "zHaveSecureEL2Ext(UNIT)"),
        (True, "secure bit", "z_get_SCR_EL3_Type_EEL2", "INT64_C(18)", "INT64_C(17)"),
        (True, "SCR source", "zSCR_GEN_read", "zSCR_EL3.zbits", "zSCR.zbits"),
        (True, "AA64 feature", "zHaveAArch64", "zFEAT_AA64EL2", "zFEAT_AA32EL2"),
        (True, "VMID constant", "VMID_NONE", "UINT64_C(0x0000)", "UINT64_C(0x0001)"),
        (True, "secure extension", "zHaveSecureEL2Ext", "zFEAT_SEL2", "zFEAT_VMID16"),
        (True, "VMID read order", "zVMID_read", "zEL2Enabled(UNIT)", "zHave16bitVMID(UNIT)"),
        (True, "VMID width", "zVMID_read", "INT64_C(16)", "INT64_C(15)"),
        (True, "VMID slice", "z_get_VTTBR_EL2_Type_VMID", "INT64_C(48)", "INT64_C(49)"),
        (True, "VMID arm", "z_get_VTCR_EL2_Type_VS", "INT64_C(19)", "INT64_C(20)"),
        (True, "bank label", "zTTBR0_read", "zTTBR0_NS;", "zTTBR0_S;"),
        (True, "security call", "zTTBR1_read", "zCurrentSecurityState", "zSecurityStateAtEL"),
        (True, "side effect", "zTTBR0_EL1_read", "goto cleanup_", "zHTTBR.zbits = 0; goto cleanup_"),
        (True, "legacy endpoint", "zTTBR1_EL1_read", "INT64_C(63)", "INT64_C(62)"),
        (True, "overlay shift", "zTTBR0_EL2_read", "INT64_C(1)", "INT64_C(0)"),
        (True, "overlay width", "zTTBR0_EL2_read", "UINT64_C(47)", "UINT64_C(46)"),
        (True, "ASID index", "z_get_TTBR0_EL1_Type_ASID", "INT64_C(48)", "INT64_C(49)"),
        (True, "CnP index", "z_get_TTBR1_EL2_Type_CnP", "INT64_C(0)", "INT64_C(2)"),
        (True, "AS width bit", "z_get_TCR_EL2_Type_AS", "INT64_C(36)", "INT64_C(35)"),
        (True, "address bit", "z"+RANGE, "INT64_C(55)", "INT64_C(56)"),
        (True, "feature index", "z"+ORDINAL, "INT64_C(82)", "INT64_C(83)"),
        (True, "vector write", "vector", "return op.data[m]", "op.data[m]=false; return op.data[m]"),
        (True, "copy direction", "copy TTBR0_EL2", "&rop->zbits", "&z_TTBR0_EL2.zbits"),
        (True, "lifetime", "startup zTTBR1_EL1_read", "CREATE(lbits)", "KILL(lbits)"),
        (True, "VMID target", "z"+context.LEAF+"10", ".zvmid =", ".zasid ="),
        (True, "caller", "z"+context.LEAF+"20", "zTTBR0_EL2_read(", "zTTBR0_EL1_read("),
    ]


def mutate(src, code, expected):
    tests = mutations()
    target = "zTTBR0_EL2_read"
    local = re.findall(r"RECREATE\(lbits\)\(&(zghz3[0-9]+)\);", code[target])
    check(len(local) == 3, "wrong overlay scratch count")
    tests.append((True, "scratch capture", target, local[1], local[0]))
    labels = re.findall(r"goto (\w+);", code[target])
    tests.append((True, "return bypass", target, "goto " + labels[0], "goto " + labels[1]))
    records = []
    for c, label, name, old, new in tests:
        parts = code if c else src
        check(old in parts[name], "missing mutation point " + label)
        changed = parts | {name: parts[name].replace(old, new, 1)}
        try:
            if c:
                value, used = compiled(changed)
                caller_fields(src, changed, used)
            else:
                value = source(changed)
        except (ValueError, KeyError):
            why = "unsupported"
        else:
            check(value != expected, "accepted mutation " + label)
            why = "different"
        records.append(["c" if c else "sail", label, why])
    return records


def project(source_text, model, impdefs, library):
    src, code = sail_parts(source_text, impdefs), c_parts(model)
    left = source(src)
    right, slots = compiled(code)
    check(left == right, "register reader programs disagree")
    sites = caller_fields(src, code, slots)
    controls = mutate(src, code, left)
    return dict(sail=left, generated=right, sites=sites, scratch=slots, controls=controls,
                runtime=runtime(library),
                source_sha256=hashes(src), generated_sha256=hashes(code))


def linked(data, tables):
    check(data.keys() == {"sail", "generated", "source_sha256", "generated_sha256", "controls", "scratch", "sites", "runtime"},
          "register projection schema")
    run_checker("reconciliation/register_paths", ["verify"], [LIBRARY, encoded(data["runtime"])])
    check(data["sites"] == SITES_EXPECTED, "wrong register field site")
    src, gen = data["source_sha256"], data["generated_sha256"]
    check(src.keys() == {"Feature", "HaveEL", "SCRType", *MODE_SAIL, *CONSTANTS, *ENUMS, *ROUTINES, *SITES, *(r+"_Type" for r in TYPES),
                         *("register "+r for r in (*REGISTERS, "FeatureImpl"))}, "wrong Sail inventory")
    check(gen.keys() == {"Feature", *CONSTANTS, *ENUMS, *C_FUNCTIONS, *CALLERS, *auxiliary(),
                         *(label+" "+n for n in (*MANAGED, *CALLERS) for label in ("globals", "startup", "finish"))},
          "wrong C inventory")
    check(all(re.fullmatch("[0-9a-f]{64}", h) for h in (*src.values(), *gen.values())), "bad body hash")
    for name in SITES:
        check(tables["bodies"][name] == [src[name], gen["z"+name]], "context body mismatch " + name)
    sizes = {k: len(v) for k, v in MANAGED.items()}
    sizes.update({"z"+context.LEAF+k: n for k, n in (("10", 10), ("20", 8), ("2", 2), ("3", 1))})
    scratch = data["scratch"]
    check({k: len(v) for k, v in scratch.items()} == sizes, "wrong scratch counts")
    cells = [n for ns in scratch.values() for n in ns]
    check(len(set(cells)) == len(cells) and all(re.fullmatch("zghz3[0-9]+", n) for n in cells), "aliased scratch")
    controls = [[("c" if c else "sail"), label] for c, label, *_ in mutations()]
    controls += [["c", "scratch capture"], ["c", "return bypass"]]
    check([row[:2] for row in data["controls"]] == controls and
          all(len(row) == 3 and row[2] in ("different", "unsupported") for row in data["controls"]),
          "missing register mutation control")
    check(data["sail"] == data["generated"], "different register projections")


def witness(data, tables):
    linked(data, tables)

    def literal(key):
        p = data[key]
        check(p.keys() == {"banks", "loads", "getters", "rangeBit", "feature", "vmid16", "sel2", "vhe", "f0", "f1", "f2", "f3", "enumeration"} and
              (len(p["banks"]), len(p["loads"]), len(p["getters"])) == (2, 4, 20), "bad program shape")

        def tag(v, names):
            check(v in names.values(), "unknown register tag")
            return "."+v

        def num(n):
            check(type(n) is int and 0 <= n < 259, "bad register index")
            return str(n)

        fields = ["⟨"+tag(ns, NAMES)+","+tag(sec, NAMES)+"⟩" for ns, sec in p["banks"]]
        for base, feed, shift, width, lo, hi in p["loads"]:
            fields.append("⟨"+tag(base, NAMES)+","+tag(feed, SOURCES)+",⟨"+num(shift)+","+num(width)+
                          "⟩,"+num(lo)+","+num(hi)+"⟩")
        fields += ["⟨"+num(lo)+","+num(width)+"⟩" for lo, width in p["getters"]]
        fields += [num(p[name]) for name in ("rangeBit", "feature", "vmid16", "sel2", "vhe", "f0", "f1", "f2", "f3")]
        return "⟨"+", ".join(fields)+"⟩"

    def enum(key):
        items = data[key]["enumeration"]
        check(len(items) == len(set(items)) == 258 and
              all(re.fullmatch(r"FEAT_[A-Za-z0-9_]+", s) for s in items), "bad feature enumeration")
        return "["+",".join('"'+s+'"' for s in items)+"]"

    return """import AddressRegisters
import ContextTables
namespace NiuePay.RegisterTables
open AddressRegisters AddressContext AddressFlow AddressInstances EmulatorCallbacks EmulatorReadback
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def sailProgram : Program := """+literal("sail")+"""
def cProgram : Program := """+literal("generated")+"""
def sailFeatures : List String := """+enum("sail")+"""
def cFeatures : List String := """+enum("generated")+"""

theorem sourceOk : sailProgram = standard := by decide +kernel
theorem targetOk : cProgram = standard := by decide +kernel
theorem featureCode :
    sailFeatures = cFeatures ∧ sailFeatures.length = 258 ∧
    sailFeatures.idxOf "FEAT_TTCNP" = sailProgram.feature.val ∧
    cFeatures.idxOf "FEAT_TTCNP" = cProgram.feature.val ∧
    sailFeatures.idxOf "FEAT_VMID16" = sailProgram.vmid16.val ∧
    cFeatures.idxOf "FEAT_VMID16" = cProgram.vmid16.val ∧
    sailFeatures.idxOf "FEAT_SEL2" = sailProgram.sel2.val ∧
    cFeatures.idxOf "FEAT_SEL2" = cProgram.sel2.val ∧
    cFeatures.idxOf "FEAT_VHE" = cProgram.vhe.val ∧
    cFeatures.idxOf "FEAT_AA64EL0" = cProgram.f0.val ∧
    cFeatures.idxOf "FEAT_AA64EL1" = cProgram.f1.val ∧
    cFeatures.idxOf "FEAT_AA64EL2" = cProgram.f2.val ∧
    cFeatures.idxOf "FEAT_AA64EL3" = cProgram.f3.val := by decide +kernel

theorem wrongOffset : { cProgram with load02 := { cProgram.load02 with low := 0 } } ≠ standard :=
  by decide +kernel
theorem wrongBank : { sailProgram with bank0 := sailProgram.bank1 } ≠ standard := by decide +kernel
theorem wrongWidth : { cProgram with aid11 := ⟨48,8⟩ } ≠ standard := by decide +kernel

theorem wrongVmid : { cProgram with vload := cProgram.load02 } ≠ standard := by decide +kernel

theorem decoded (q : Config) (s : Snapshot) :
    inspect false sailProgram ContextTables.source q s = some (expected q s) ∧
    inspect true cProgram ContextTables.target q s = some (expected q s) :=
  ⟨exactFields sourceOk ContextTables.sourceValid false q s,
   exactFields targetOk ContextTables.targetValid true q s⟩

variable {α : Type}

theorem paired (q : Config) (s : Snapshot) (step : α → Action → Option α)
    (f : α → Event → Option α) (x : α) (a : Query) :
    drive false sailProgram ContextTables.source q s step f x a =
    drive true cProgram ContextTables.target q s step f x a :=
  AddressRegisters.trace sourceOk targetOk ContextTables.sourceValid ContextTables.targetValid q s step f x a

theorem crossRevision (q : Config) (s : Snapshot) (dep : α → Dependency → Option α)
    (idle : ∀ y d, dep y d = some y) (f : α → Event → Option α) (x : α) (a : Query) :
    drive true cProgram ContextTables.target q s (effect dep) f x a = play f x snapshot a :=
  AddressRegisters.historic targetOk ContextTables.targetValid q s dep idle f x a

#print axioms sourceOk
#print axioms targetOk
#print axioms featureCode
#print axioms wrongOffset
#print axioms wrongBank
#print axioms wrongWidth
#print axioms wrongVmid
#print axioms decoded
#print axioms paired
#print axioms crossRevision
end NiuePay.RegisterTables
"""
