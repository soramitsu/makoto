"""Control skeletons below ELIsInHost and EL2Enabled, with alpha-renamed
local names and labels. See REGISTER-SOURCE-NOTICES.txt for upstream terms.

These paths are checked in their entirety, including unreachable arms.
The constant HaveEL answer precludes the secure-only fallback of
IsSecureEL2Enabled and the failed SCR_GEN_read assertion. The only calls
to ELIsInHost use EL0 or EL2, so the default match arm is unreachable.
"""
import re


SAIL = {
    "ELIsInHost": """
function ELIsInHost el = {
    if not_bool(HaveVirtHostExt()) | ELUsingAArch32(EL2) then {
        return(false)
    };
    match el {
      ? if ? == EL3 => {
          return(false)
      },
      ? if ? == EL2 => {
          return(EL2Enabled() & HCR_EL2[E2H] == 0b1)
      },
      ? if ? == EL1 => {
          return(false)
      },
      ? if ? == EL0 => {
          return(EL2Enabled() & (HCR_EL2[E2H] @ HCR_EL2[TGE]) == 0b11)
      },
      _ => {
          Unreachable();
          return(undefined : bool)
      }
    }
}""",
    "EL2Enabled": """
function EL2Enabled () = {
    return(HaveEL(EL2) & ((not_bool(HaveEL(EL3)) | SCR_GEN_read()[NS] == 0b1) | IsSecureEL2Enabled()))
}""",
    "IsSecureEL2Enabled": """
function IsSecureEL2Enabled () = {
    if HaveEL(EL2) & HaveSecureEL2Ext() then {
        if HaveEL(EL3) then {
            if not_bool(ELUsingAArch32(EL3)) & SCR_EL3[EEL2] == 0b1 then {
                return(true)
            } else {
                return(false)
            }
        } else {
            return(SecureOnlyImplementation())
        }
    } else {
        return(false)
    }
}""",
    "HaveAArch64": """
function HaveAArch64 () = {
    return(((IsFeatureImplemented(FEAT_AA64EL0) | IsFeatureImplemented(FEAT_AA64EL1)) | IsFeatureImplemented(FEAT_AA64EL2)) | IsFeatureImplemented(FEAT_AA64EL3))
}""",
    "SCR_GEN_read": """
function SCR_GEN_read () = {
    assert(HaveEL(EL3));
    r : bits(64) = undefined;
    if not_bool(HaveAArch64()) then {
        r = ZeroExtend(SCR.bits, 64)
    } else {
        r = SCR_EL3.bits
    };
    return(Mk_SCRType(r))
}""",
}

C = {
    "zELIsInHost": """
bool zELIsInHost(uint64_t zel)
{
  __label__ case_1, case_2, case_3, case_4, case_5, finish_match_1, end_function_1, end_block_exception_1;
  bool zcbz31;
  {
    bool zgaz31;
    {
      bool zgaz32;
      {
        bool zgaz33; zgaz33 = zHaveVirtHostExt(UNIT);
        zgaz32 = not(zgaz33);
      }
      bool zgsz31;
      if (zgaz32) {  zgsz31 = true;  } else {  zgsz31 = zELUsingAArch32(zEL2);  }
      zgaz31 = zgsz31;
    }
    unit zgsz32;
    if (zgaz31) {
      __label__ cleanup_1, end_cleanup_1;
      zcbz31 = false;
      goto cleanup_1; goto end_cleanup_1;
    cleanup_1: ; goto end_function_1; end_cleanup_1: ;
    } else {  zgsz32 = UNIT;  }
  }
  bool zgsz33;
  {
    __label__ cleanup_2, end_cleanup_2;
    uint64_t zzL; zzL = zel;
    bool zgsz34; zgsz34 = (zzL == zEL3);
    if (!(zgsz34)) { goto case_1; }
    zcbz31 = false;
    goto cleanup_2; goto finish_match_1; goto end_cleanup_2;
  cleanup_2: ; goto end_function_1; end_cleanup_2: ;
  }
case_1: ;
  {
    __label__ cleanup_3, end_cleanup_3;
    uint64_t zuz31; zuz31 = zel;
    bool zgsz35; zgsz35 = (zuz31 == zEL2);
    if (!(zgsz35)) { goto case_2; }
    bool zgaz34;
    {
      bool zgaz35; zgaz35 = zEL2Enabled(UNIT);
      bool zgsz36;
      if (zgaz35) {
        uint64_t zgaz36; zgaz36 = z_get_HCR_EL2_Type_E2H(zHCR_EL2);
        zgsz36 = (zgaz36 == UINT64_C(0b1));
      } else {  zgsz36 = false;  }
      zgaz34 = zgsz36;
    }
    zcbz31 = zgaz34;
    goto cleanup_3; goto finish_match_1; goto end_cleanup_3;
  cleanup_3: ; goto end_function_1; end_cleanup_3: ;
  }
case_2: ;
  {
    __label__ cleanup_4, end_cleanup_4;
    uint64_t zuz32; zuz32 = zel;
    bool zgsz37; zgsz37 = (zuz32 == zEL1);
    if (!(zgsz37)) { goto case_3; }
    zcbz31 = false;
    goto cleanup_4; goto finish_match_1; goto end_cleanup_4;
  cleanup_4: ; goto end_function_1; end_cleanup_4: ;
  }
case_3: ;
  {
    __label__ cleanup_5, end_cleanup_5;
    uint64_t zuz33; zuz33 = zel;
    bool zgsz38; zgsz38 = (zuz33 == zEL0);
    if (!(zgsz38)) { goto case_4; }
    bool zgaz37;
    {
      bool zgaz38; zgaz38 = zEL2Enabled(UNIT);
      bool zgsz39;
      if (zgaz38) {
        uint64_t zgaz39;
        {
          uint64_t zgaz310; zgaz310 = z_get_HCR_EL2_Type_E2H(zHCR_EL2);
          uint64_t zgaz311; zgaz311 = z_get_HCR_EL2_Type_TGE(zHCR_EL2);
          zgaz39 = (zgaz310 << 1) | zgaz311;
        }
        zgsz39 = (zgaz39 == UINT64_C(0b11));
      } else {  zgsz39 = false;  }
      zgaz37 = zgsz39;
    }
    zcbz31 = zgaz37;
    goto cleanup_5; goto finish_match_1; goto end_cleanup_5;
  cleanup_5: ; goto end_function_1; end_cleanup_5: ;
  }
case_4: ;
  {
    __label__ cleanup_6, end_cleanup_6;
    {
      unit zgsz310; zgsz310 = zUnreachable(UNIT);
    }
    zcbz31 = false;
    goto cleanup_6; goto finish_match_1; goto end_cleanup_6;
  cleanup_6: ; goto end_function_1; end_cleanup_6: ;
  }
case_5: ;
finish_match_1: ;
  zcbz31 = zgsz33;
end_function_1: ;
  return zcbz31;
end_block_exception_1: ;
  return false;
}""",
    "zEL2Enabled": """
bool zEL2Enabled(unit zgsz31)
{
  __label__ cleanup_1, end_cleanup_1, end_function_1, end_block_exception_1;
  bool zcbz31;
  {
    bool zgaz31; zgaz31 = zHaveEL(zEL2);
    bool zgsz32;
    if (zgaz31) {
      bool zgaz32;
      {
        bool zgaz33;
        {
          bool zgaz34; zgaz34 = zHaveEL(zEL3);
          zgaz33 = not(zgaz34);
        }
        bool zgsz33;
        if (zgaz33) {  zgsz33 = true;  } else {
          uint64_t zgaz35;
          {
            struct zSCRType zghz31;
            zghz31 = zSCR_GEN_read(UNIT);
            zgaz35 = z_get_SCRType_NS(zghz31);
          }
          zgsz33 = (zgaz35 == UINT64_C(0b1));
        }
        zgaz32 = zgsz33;
      }
      bool zgsz34;
      if (zgaz32) {  zgsz34 = true;  } else {  zgsz34 = zIsSecureEL2Enabled(UNIT);  }
      zgsz32 = zgsz34;
    } else {  zgsz32 = false;  }
    zcbz31 = zgsz32;
  }
  goto cleanup_1; goto end_cleanup_1;
cleanup_1: ;
  goto end_function_1;
end_cleanup_1: ;
end_function_1: ;
  return zcbz31;
end_block_exception_1: ;
  return false;
}""",
    "zIsSecureEL2Enabled": """
bool zIsSecureEL2Enabled(unit zgsz31)
{
  __label__ end_function_1, end_block_exception_1;
  bool zcbz31;
  bool zgaz31;
  {
    bool zgaz32; zgaz32 = zHaveEL(zEL2);
    bool zgsz32;
    if (zgaz32) {  zgsz32 = zHaveSecureEL2Ext(UNIT);  } else {  zgsz32 = false;  }
    zgaz31 = zgsz32;
  }
  if (zgaz31) {
    bool zgaz33; zgaz33 = zHaveEL(zEL3);
    if (zgaz33) {
      bool zgaz34;
      {
        bool zgaz35;
        {
          bool zgaz36; zgaz36 = zELUsingAArch32(zEL3);
          zgaz35 = not(zgaz36);
        }
        bool zgsz33;
        if (zgaz35) {
          uint64_t zgaz37; zgaz37 = z_get_SCR_EL3_Type_EEL2(zSCR_EL3);
          zgsz33 = (zgaz37 == UINT64_C(0b1));
        } else {  zgsz33 = false;  }
        zgaz34 = zgsz33;
      }
      if (zgaz34) {
        __label__ cleanup_1, end_cleanup_1;
        zcbz31 = true;
        goto cleanup_1; goto end_cleanup_1;
      cleanup_1: ; goto end_function_1; end_cleanup_1: ;
      } else {
        __label__ cleanup_2, end_cleanup_2;
        zcbz31 = false;
        goto cleanup_2; goto end_cleanup_2;
      cleanup_2: ; goto end_function_1; end_cleanup_2: ;
      }
    } else {
      __label__ cleanup_3, end_cleanup_3;
      zcbz31 = true;
      goto cleanup_3; goto end_cleanup_3;
    cleanup_3: ; goto end_function_1; end_cleanup_3: ;
    }
  } else {
    __label__ cleanup_4, end_cleanup_4;
    zcbz31 = false;
    goto cleanup_4; goto end_cleanup_4;
  cleanup_4: ; goto end_function_1; end_cleanup_4: ;
  }
end_function_1: ;
  return zcbz31;
end_block_exception_1: ;
  return false;
}""",
    "zHaveAArch64": """
bool zHaveAArch64(unit zgsz31)
{
  __label__ cleanup_1, end_cleanup_1, end_function_1, end_block_exception_1;
  bool zcbz31;
  {
    bool zgaz31;
    {
      bool zgaz32;
      {
        bool zgaz33; zgaz33 = zIsFeatureImplemented(zFEAT_AA64EL0);
        bool zgsz32;
        if (zgaz33) {  zgsz32 = true;  } else {  zgsz32 = zIsFeatureImplemented(zFEAT_AA64EL1);  }
        zgaz32 = zgsz32;
      }
      bool zgsz33;
      if (zgaz32) {  zgsz33 = true;  } else {  zgsz33 = zIsFeatureImplemented(zFEAT_AA64EL2);  }
      zgaz31 = zgsz33;
    }
    bool zgsz34;
    if (zgaz31) {  zgsz34 = true;  } else {  zgsz34 = zIsFeatureImplemented(zFEAT_AA64EL3);  }
    zcbz31 = zgsz34;
  }
  goto cleanup_1; goto end_cleanup_1;
cleanup_1: ;
  goto end_function_1;
end_cleanup_1: ;
end_function_1: ;
  return zcbz31;
end_block_exception_1: ;
  return false;
}""",
    "zSCR_GEN_read": """
struct zSCRType zSCR_GEN_read(unit zgsz31)
{
  __label__ cleanup_1, end_cleanup_1, end_function_1, end_block_exception_1;
  struct zSCRType zghz31;
  {
    bool zgaz31; zgaz31 = zHaveEL(zEL3);
    unit zgsz32; zgsz32 = sail_assert(zgaz31, "SOURCE_POSITION");
  }
  uint64_t zr; zr = UINT64_C(0x0000000000000000);
  {
    bool zgaz32;
    {
      bool zgaz33; zgaz33 = zHaveAArch64(UNIT);
      zgaz32 = not(zgaz33);
    }
    unit zgsz33;
    if (zgaz32) {
      uint64_t zgaz34; zgaz34 = zSCR.zbits;
      {
        RECREATE(lbits)(&zghz32);
        CONVERT_OF(lbits, fbits)(&zghz32, zgaz34, UINT64_C(32) , true);
        RECREATE(sail_int)(&zghz33);
        CONVERT_OF(sail_int, mach_int)(&zghz33, INT64_C(64));
        RECREATE(lbits)(&zghz34);
        zero_extend(&zghz34, zghz32, zghz33);
        zr = CONVERT_OF(fbits, lbits)(zghz34, true);
      }
      zgsz33 = UNIT;
    } else {
      zr = zSCR_EL3.zbits;
      zgsz33 = UNIT;
    }
  }
  zghz31 = zMk_SCRType(zr);
  goto cleanup_1; goto end_cleanup_1;
cleanup_1: ;
  goto end_function_1;
end_cleanup_1: ;
end_function_1: ;
  return zghz31;
end_block_exception_1: ;
  struct zSCRType zcbz31 = { .zbits = UINT64_C(0xdeadc0de) };
  return zcbz31;
}""",
    "zMk_SCRType": """
struct zSCRType zMk_SCRType(uint64_t zv)
{
  __label__ end_function_1, end_block_exception_1;
  struct zSCRType zghz31;
  zghz31.zbits = zv;
end_function_1: ;
  return zghz31;
end_block_exception_1: ;
  struct zSCRType zcbz31 = { .zbits = UINT64_C(0xdeadc0de) };
  return zcbz31;
}""",
}


def reader_location(body):
    # Only the diagnostic location is immaterial on a true assertion.
    location, = re.findall(r'"(src/v8_base\.sail:[0-9]+\.22-[0-9]+\.23)"', body)
    first, last = location.split(":")[1].split("-")
    if first.split(".")[0] != last.split(".")[0]:
        raise ValueError("cross-line assertion location")
    return location
