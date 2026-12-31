unit zdecode_demo(uint64_t zimm)
{
  return UNIT;
}

unit z__DecodeA64(sail_int zpc, uint64_t zopcode)
{
  __label__ case_1, case_2, finish_match_1, end_function_1, end_block_exception_1;
  unit zresult;
  {
    uint64_t zfirst; zfirst = zopcode;
    uint64_t ztop; ztop = (safe_rshift(UINT64_MAX, 64 - 2) & (zfirst >> INT64_C(30)));
    bool zroute; zroute = (ztop == UINT64_C(0b11));
    if (!(zroute)) { goto case_1; }
    {
      zresult = z__DecodeA64_Demo(zpc, zopcode);
      if (have_exception) { goto end_block_exception_1; }
    }
    goto finish_match_1;
  }
case_1: ;
  {
    uint64_t zsecond; zsecond = zopcode;
    {
      zresult = z__DecodeA64_Empty(zpc, zopcode);
      if (have_exception) { goto end_block_exception_1; }
    }
    goto finish_match_1;
  }
case_2: ;
finish_match_1: ;
end_function_1: ; return zresult;
end_block_exception_1: ; return UNIT;
}

unit z__DecodeA64_Empty(sail_int zgsz30, uint64_t zgsz31)
{
  __label__ end_function_2, end_block_exception_2;
  unit zresult;
  struct zexception zmiss;
  CREATE(zexception)(&zmiss);
  zError_Undefined(&zmiss, UNIT);
  COPY(zexception)(current_exception, zmiss);
  have_exception = true;
  COPY(sail_string)(throw_location, "src/demo.sail:1.2-1.5");
  KILL(zexception)(&zmiss);
  goto end_block_exception_2;
  KILL(zexception)(&zmiss);
end_function_2: ; return zresult;
end_block_exception_2: ; return UNIT;
}

sail_int zghz31;
sail_int zghz32;

void startup_z__DecodeA64_Demo(void)
{
  CREATE(sail_int)(&zghz31);
  CREATE(sail_int)(&zghz32);
}

unit z__DecodeA64_Demo(sail_int zgsz30, uint64_t zgsz31)
{
  __label__ case_3, case_4, finish_match_3, end_function_3, end_block_exception_3;
  unit zresult;
  struct ztuple_z8z5izCz0z5bv32z9 zmergez3var;
  CREATE(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
  COPY(sail_int)(&((&zmergez3var)->ztup0), zgsz30);
  zmergez3var.ztup1 = zgsz31;
  {
    RECREATE(sail_int)(&zghz31);
    COPY(sail_int)(&zghz31, zmergez3var.ztup0);
    uint64_t zword; zword = zmergez3var.ztup1;
    bool zneed;
    {
      uint64_t zfield; zfield = (safe_rshift(UINT64_MAX, 64 - 2) & (zword >> INT64_C(30)));
      zneed = (zfield == UINT64_C(0x3));
    }
    bool zpass;
    if (zneed) {
      bool zavoid; zavoid = (zword != UINT64_C(0xFFFFFFFF));
      bool znext;
      if (zavoid) {
        bool zneg;
        {
          bool zmatch;
          {
            __label__ case_5, case_6, finish_match_5;
            uint64_t zlow; zlow = (safe_rshift(UINT64_MAX, 64 - 5) & (zword >> INT64_C(0)));
            {
              uint64_t zcopy; zcopy = zlow;
              uint64_t zhigh; zhigh = (safe_rshift(UINT64_MAX, 64 - 2) & (zcopy >> INT64_C(3)));
              bool ztest; ztest = (zhigh == UINT64_C(0b11));
              if (!(ztest)) { goto case_5; }
              zmatch = true; goto finish_match_5;
            }
            case_5: ; { zmatch = false; goto finish_match_5; }
            case_6: ; finish_match_5: ;
          }
          zneg = not(zmatch);
        }
        bool zsigned;
        if (zneg) {
          {
            RECREATE(sail_int)(&zghz32);
            CONVERT_OF(sail_int, mach_int)(&zghz32, INT64_C(17));
            zsigned = lt(zSEE, zghz32);
          }
        } else { zsigned = false; }
        znext = zsigned;
      } else { znext = false; }
      zpass = znext;
    } else { zpass = false; }
    bool zok; zok = zpass;
    if (!(zok)) { goto case_3; }
    {
      CONVERT_OF(sail_int, mach_int)(&zSEE, INT64_C(17));
      unit zstored; zstored = UNIT;
    }
    uint64_t zimm; zimm = (safe_rshift(UINT64_MAX, 64 - 6) & (zword >> INT64_C(8)));
    bool zinvalid;
    {
      uint64_t zbits;
      {
        fbits zbit; zbit = (UINT64_C(1) & (zword >> INT64_C(2)));
        zbits = UINT64_C(0b0);
        zbits = update_fbits(zbits, INT64_C(0), zbit);
      }
      zinvalid = (zbits != UINT64_C(0b1));
    }
    if (zinvalid) {
      struct zexception zfault;
      CREATE(zexception)(&zfault);
      zError_ConstrainedUnpredictable(&zfault, UNIT);
      COPY(zexception)(current_exception, zfault);
      have_exception = true;
      COPY(sail_string)(throw_location, "src/demo.sail:7.2-7.9");
      KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
      KILL(zexception)(&zfault); goto end_block_exception_3; KILL(zexception)(&zfault);
    } else {
      {
        zresult = zdecode_demo(zimm);
        if (have_exception) {
          KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
          goto end_block_exception_3;
        }
      }
    }
    goto finish_match_3;
  }
case_3: ;
  {
    struct zexception zmiss;
    CREATE(zexception)(&zmiss);
    zError_Undefined(&zmiss, UNIT);
    COPY(zexception)(current_exception, zmiss);
    have_exception = true;
    COPY(sail_string)(throw_location, "src/demo.sail:9.1-9.8");
    KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
    KILL(zexception)(&zmiss); goto end_block_exception_3; KILL(zexception)(&zmiss);
    goto finish_match_3;
  }
case_4: ;
finish_match_3: ;
  KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
end_function_3: ; return zresult;
end_block_exception_3: ; return UNIT;
}

void finish_z__DecodeA64_Demo(void)
{
  KILL(sail_int)(&zghz32);
  KILL(sail_int)(&zghz31);
}

void model_init(void)
{
  setup_rts();
  current_exception = sail_new(struct zexception);
  CREATE(zexception)(current_exception);
  throw_location = sail_new(sail_string);
  CREATE(sail_string)(throw_location);
  startup_z__DecodeA64_Demo();
  create_letbind_72();
  return;
}

void model_fini(void)
{
  kill_letbind_73();
  kill_letbind_72();
  finish_z__DecodeA64_Demo();
  return;
}
