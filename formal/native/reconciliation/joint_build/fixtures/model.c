/* small model of the generated layout */
sail_int zghz329000;
sail_int zghz329011;

void zCPYSizzeChoice(sail_int *zcbz314534, uint64_t ztoaddress, uint64_t zfromaddress, uint64_t zcpysizze)
{
  RECREATE(sail_int)(&zghz329000);
  CONVERT_OF(sail_int, mach_int)(&zghz329000, INT64_C(0));
  COPY(sail_int)((*(&zcbz314534)), zghz329000);
end_block_exception_151824: ;
}

bool znot_bool(bool zb)
{
  return !zb;
}

void zSETSizzeChoice(sail_int *zcbz314572, uint64_t ztoaddress, uint64_t zsetsizze, sail_int zAlignSizze)
{
  RECREATE(sail_int)(&zghz329011);
  CONVERT_OF(sail_int, mach_int)(&zghz329011, INT64_C(0));
  COPY(sail_int)((*(&zcbz314572)), zghz329011);
end_block_exception_152014: ;
}

unit zexecute_aarch64_instrs_memory_mcpymset_cpy(uint64_t zd)
{
  sail_int zgsz3;
  zCPYSizzeChoice(&zgsz3, zd, zd, zd);
  return UNIT;
}

unit zexecute_aarch64_instrs_memory_mcpymset_cpyf(uint64_t zd)
{
  sail_int zgsz3;
  zCPYSizzeChoice(&zgsz3, zd, zd, zd);
  znot_bool(true);
  return UNIT;
}

unit zexecute_aarch64_instrs_memory_mcpymset_set(uint64_t zd)
{
  sail_int zgsz3;
  zSETSizzeChoice(&zgsz3, zd, zd, zd);
  return UNIT;
}

unit zexecute_aarch64_instrs_memory_mcpymset_setg(uint64_t zd)
{
  sail_int zgsz3;
  zSETSizzeChoice(&zgsz3, zd, zd, zd);
  return UNIT;
}

/* end */
