// register Branchtypetaken
enum zBranchType zBranchtypetaken;

unit zBranchTo(lbits ztarget, enum zBranchType zbranch_type, bool zbranch_conditional)
{
  return zHint_Branch(zbranch_type);
}

unit zBranchNotTaken(enum zBranchType zbranchtype, bool zbranch_conditional)
{
  return UNIT;
}

uint64_t zAArch64_BranchAddr(uint64_t zvaddress, uint64_t zel)
{
  return zvaddress;
}

void zAddrTop(sail_int *zcbz3801, uint64_t zaddress, bool zIsInstr, uint64_t zel)
{
  CONVERT_OF(sail_int, mach_int)(zcbz3801, INT64_C(55));
}

bool zUsingAArch32(unit zgsz31204)
{
  return false;
}

bool zHaveBRBExt(unit zgsz31890)
{
  return true;
}

bool zHaveStatisticalProfiling(unit zgsz31828)
{
  return true;
}

unit zHint_Branch(enum zBranchType zhint)
{
  zBranchtypetaken = zhint;
  return UNIT;
}

unit z__Fetch(unit zgsz32)
{
  bool zgaz37;
  zgaz37 = eq_zBranchType(zBranchtypetaken, zBranchType_RESET);
  if (zgaz37) {
    zBranchtypetaken = zBranchType_UNKNOWN;
  }
  return UNIT;
}

unit zinitialize_registers(unit zgsz33)
{
  zBranchtypetaken = zundefined_BranchType(UNIT);
  return UNIT;
}
