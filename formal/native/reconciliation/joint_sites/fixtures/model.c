#include "sail.h"
lbits zghz3180;
  CREATE(lbits)(&zghz3180);
  KILL(lbits)(&zghz3180);
lbits zghz318352;
lbits zghz318353;
  CREATE(lbits)(&zghz318352);
  CREATE(lbits)(&zghz318353);
  KILL(lbits)(&zghz318353);
  KILL(lbits)(&zghz318352);
lbits zghz3120387;
lbits zghz3120389;
  CREATE(lbits)(&zghz3120387);
  CREATE(lbits)(&zghz3120389);
  KILL(lbits)(&zghz3120389);
  KILL(lbits)(&zghz3120387);
lbits zghz3120503;
lbits zghz3120505;
  CREATE(lbits)(&zghz3120503);
  CREATE(lbits)(&zghz3120505);
  KILL(lbits)(&zghz3120505);
  KILL(lbits)(&zghz3120503);
lbits zghz3131227;
lbits zghz3131228;
  CREATE(lbits)(&zghz3131227);
  CREATE(lbits)(&zghz3131228);
  KILL(lbits)(&zghz3131228);
  KILL(lbits)(&zghz3131227);
lbits zghz3131506;
lbits zghz3131507;
  CREATE(lbits)(&zghz3131506);
  CREATE(lbits)(&zghz3131507);
  KILL(lbits)(&zghz3131507);
  KILL(lbits)(&zghz3131506);
lbits zghz3131671;
lbits zghz3131673;
  CREATE(lbits)(&zghz3131671);
  CREATE(lbits)(&zghz3131673);
  KILL(lbits)(&zghz3131673);
  KILL(lbits)(&zghz3131671);
lbits zghz3131857;
lbits zghz3131859;
  CREATE(lbits)(&zghz3131857);
  CREATE(lbits)(&zghz3131859);
  KILL(lbits)(&zghz3131859);
  KILL(lbits)(&zghz3131857);
void zASR_C(struct ztuple_z8z5bvzCz0z5bv1z9 *zcbz382, lbits zx, sail_int zshift)
{
  __label__ end_function_209, end_block_exception_210, end_function_152312;

  fbits zcarry_out;
  {
    bool zgaz3141;
    {
      bool zgaz3140;
      {
        RECREATE(sail_int)(&zghz3190);
        CONVERT_OF(sail_int, mach_int)(&zghz3190, INT64_C(0));
        zgaz3140 = eq_int(zshift, zghz3190);
      }
      bool zgsz353;
      if (zgaz3140) {  zgsz353 = true;  } else {
        RECREATE(sail_int)(&zghz3188);
        length_lbits(&zghz3188, zx);
        {
          RECREATE(sail_int)(&zghz3189);
          CONVERT_OF(sail_int, mach_int)(&zghz3189, INT64_C(0));
          zgsz353 = eq_int(zghz3188, zghz3189);
        }
      }
      zgaz3141 = zgsz353;
    }
    if (zgaz3141) {  zcarry_out = UINT64_C(0);  } else {
      bool zgaz3143;
      {
        RECREATE(sail_int)(&zghz3187);
        length_lbits(&zghz3187, zx);
        zgaz3143 = gteq(zshift, zghz3187);
      }
      if (zgaz3143) {
        RECREATE(sail_int)(&zghz3184);
        {
          RECREATE(sail_int)(&zghz3185);
          length_lbits(&zghz3185, zx);
          {
            RECREATE(sail_int)(&zghz3186);
            CONVERT_OF(sail_int, mach_int)(&zghz3186, INT64_C(1));
            sub_int(&zghz3184, zghz3185, zghz3186);
          }
        }
        zcarry_out = bitvector_access(zx, zghz3184);
      } else {
        RECREATE(sail_int)(&zghz3181);
        {
          RECREATE(sail_int)(&zghz3182);
          z__id(&zghz3182, zshift);
          {
            RECREATE(sail_int)(&zghz3183);
            CONVERT_OF(sail_int, mach_int)(&zghz3183, INT64_C(1));
            sub_int(&zghz3181, zghz3182, zghz3183);
          }
        }
        zcarry_out = bitvector_access(zx, zghz3181);
      }
    }
  }
  RECREATE(lbits)(&zghz3180);
  arith_shiftr(&zghz3180, zx, zshift);
  uint64_t zgsz354;
  zgsz354 = UINT64_C(0b0);
  zgsz354 = update_fbits(zgsz354, INT64_C(0), zcarry_out);
  struct ztuple_z8z5bvzCz0z5bv1z9 zgsz355;
  CREATE(ztuple_z8z5bvzCz0z5bv1z9)(&zgsz355);
  COPY(lbits)(&((&zgsz355)->ztup0), zghz3180);
  zgsz355.ztup1 = zgsz354;
  COPY(ztuple_z8z5bvzCz0z5bv1z9)((*(&zcbz382)), zgsz355);
  KILL(ztuple_z8z5bvzCz0z5bv1z9)(&zgsz355);

end_function_209: ;
  goto end_function_152312;
end_block_exception_210: ;
  goto end_function_152312;
end_function_152312: ;
}
sbits zShiftReg(sail_int zreg, enum zShiftType zshiftype, sail_int zamount, int64_t zN)
{
  __label__ cleanup_16685, end_cleanup_16686, end_function_16684, end_block_exception_16687;

  sbits zcbz32882;
  zcbz32882 = zX_read(zreg, zN);
  {
    __label__ case_16680, case_16681, case_16682, case_16683, finish_match_16679;

    /* Case with num_cases: 4 */
    unit zgsz316111;
    {
      if ((zShiftType_LSL != zshiftype)) goto case_16680;
      {
        RECREATE(lbits)(&zghz318356);
        CONVERT_OF(lbits, sbits)(&zghz318356, zcbz32882, true);
        RECREATE(lbits)(&zghz318357);
        shiftl(&zghz318357, zghz318356, zamount);
        zcbz32882 = CONVERT_OF(sbits, lbits)(zghz318357, true);
      }
      zgsz316111 = UNIT;
      goto finish_match_16679;
    }
  case_16680: ;
    {
      if ((zShiftType_LSR != zshiftype)) goto case_16681;
      {
        RECREATE(lbits)(&zghz318354);
        CONVERT_OF(lbits, sbits)(&zghz318354, zcbz32882, true);
        RECREATE(lbits)(&zghz318355);
        shiftr(&zghz318355, zghz318354, zamount);
        zcbz32882 = CONVERT_OF(sbits, lbits)(zghz318355, true);
      }
      zgsz316111 = UNIT;
      goto finish_match_16679;
    }
  case_16681: ;
    {
      if ((zShiftType_ASR != zshiftype)) goto case_16682;
      {
        RECREATE(lbits)(&zghz318352);
        CONVERT_OF(lbits, sbits)(&zghz318352, zcbz32882, true);
        RECREATE(lbits)(&zghz318353);
        arith_shiftr(&zghz318353, zghz318352, zamount);
        zcbz32882 = CONVERT_OF(sbits, lbits)(zghz318353, true);
      }
      zgsz316111 = UNIT;
      goto finish_match_16679;
    }
  case_16682: ;
    {
      if ((zShiftType_ROR != zshiftype)) goto case_16683;
      {
        bool zgaz319347;
        {
          bool zgaz319346;
          {
            int64_t zgaz319344;
            {
              RECREATE(sail_int)(&zghz318350);
              CONVERT_OF(sail_int, mach_int)(&zghz318350, zN);
              RECREATE(sail_int)(&zghz318351);
              z__id(&zghz318351, zghz318350);
              zgaz319344 = CONVERT_OF(mach_int, sail_int)(zghz318351);
            }
            zgaz319346 = (zgaz319344 > INT64_C(0));
          }
          bool zgsz316115;
          if (zgaz319346) {
            RECREATE(sail_int)(&zghz318348);
            z__id(&zghz318348, zamount);
            {
              RECREATE(sail_int)(&zghz318349);
              CONVERT_OF(sail_int, mach_int)(&zghz318349, INT64_C(0));
              zgsz316115 = gteq(zghz318348, zghz318349);
            }
          } else {  zgsz316115 = false;  }
          zgaz319347 = zgsz316115;
        }
        unit zgsz316116;
        zgsz316116 = sail_assert(zgaz319347, "src/v8_base.sail:35826.52-35826.53");
      }
      {
        RECREATE(lbits)(&zghz318346);
        CONVERT_OF(lbits, sbits)(&zghz318346, zcbz32882, true);
        RECREATE(lbits)(&zghz318347);
        zROR(&zghz318347, zghz318346, zamount);
        zcbz32882 = CONVERT_OF(sbits, lbits)(zghz318347, true);
      }
      zgsz316111 = UNIT;
      goto finish_match_16679;
    }
  case_16683: ;
    sail_match_failure("ShiftReg");
  finish_match_16679: ;
    unit zgsz316118;
    zgsz316118 = zgsz316111;
  }
  goto cleanup_16685;
  /* unreachable after return */
  goto end_cleanup_16686;
cleanup_16685: ;
  goto end_function_16684;
end_cleanup_16686: ;
end_function_16684: ;
  return zcbz32882;
end_block_exception_16687: ;

  return undefined_sbits();
}
unit zexecute_ASR_Z_P_ZZ__(int64_t zVL, int64_t zdn, int64_t zesizze, int64_t zg, int64_t zm)
{
  __label__ case_69502, finish_match_69501, end_function_69511, end_block_exception_69512;

  unit zcbz39670;
  {
    unit zgsz3133678;
    {
      zgsz3133678 = zCheckSVEEnabled(UNIT);
      if (have_exception) {

        goto end_block_exception_69512;
      }
    }
  }
  /* Case with num_cases: 1 */
  unit zgsz3133679;
  {
    __label__ case_69504, finish_match_69503;

    int64_t zVLshadowz31864;
    zVLshadowz31864 = zVL;
    int64_t zgaz3239984;
    {
      RECREATE(sail_int)(&zghz3120419);
      CONVERT_OF(sail_int, mach_int)(&zghz3120419, zVLshadowz31864);
      RECREATE(sail_int)(&zghz3120420);
      CONVERT_OF(sail_int, mach_int)(&zghz3120420, INT64_C(8));
      RECREATE(sail_int)(&zghz3120421);
      ediv_int(&zghz3120421, zghz3120419, zghz3120420);
      zgaz3239984 = CONVERT_OF(mach_int, sail_int)(zghz3120421);
    }
    /* Case with num_cases: 1 */
    {
      __label__ case_69506, finish_match_69505;

      int64_t zPL;
      zPL = zgaz3239984;
      int64_t zgaz3239985;
      {
        RECREATE(sail_int)(&zghz3120416);
        CONVERT_OF(sail_int, mach_int)(&zghz3120416, zVLshadowz31864);
        RECREATE(sail_int)(&zghz3120417);
        CONVERT_OF(sail_int, mach_int)(&zghz3120417, zesizze);
        RECREATE(sail_int)(&zghz3120418);
        ediv_int(&zghz3120418, zghz3120416, zghz3120417);
        zgaz3239985 = CONVERT_OF(mach_int, sail_int)(zghz3120418);
      }
      /* Case with num_cases: 1 */
      unit zgsz3133681;
      {
        int64_t zelements;
        zelements = zgaz3239985;
        RECREATE(lbits)(&zghz3120372);
        {
          RECREATE(sail_int)(&zghz3120414);
          CONVERT_OF(sail_int, mach_int)(&zghz3120414, zg);
          RECREATE(sail_int)(&zghz3120415);
          CONVERT_OF(sail_int, mach_int)(&zghz3120415, zPL);
          zP_read(&zghz3120372, zghz3120414, zghz3120415);
        }
        RECREATE(lbits)(&zghz3120373);
        {
          RECREATE(sail_int)(&zghz3120412);
          CONVERT_OF(sail_int, mach_int)(&zghz3120412, zdn);
          RECREATE(sail_int)(&zghz3120413);
          CONVERT_OF(sail_int, mach_int)(&zghz3120413, zVLshadowz31864);
          zZ_read(&zghz3120373, zghz3120412, zghz3120413);
        }
        RECREATE(lbits)(&zghz3120374);
        {
          bool zgaz3239992;
          {
            RECREATE(sail_int)(&zghz3120411);
            CONVERT_OF(sail_int, mach_int)(&zghz3120411, zesizze);
            zgaz3239992 = zAnyActiveElement(zghz3120372, zghz3120411);
          }
          if (zgaz3239992) {
            {
              RECREATE(sail_int)(&zghz3120409);
              CONVERT_OF(sail_int, mach_int)(&zghz3120409, zm);
              RECREATE(sail_int)(&zghz3120410);
              CONVERT_OF(sail_int, mach_int)(&zghz3120410, zVLshadowz31864);
              zZ_read(&zghz3120374, zghz3120409, zghz3120410);
            }
          } else {
            {
              RECREATE(sail_int)(&zghz3120408);
              CONVERT_OF(sail_int, mach_int)(&zghz3120408, zVLshadowz31864);
              zZeros(&zghz3120374, zghz3120408);
            }
          }
        }
        RECREATE(lbits)(&zghz3120375);
        {
          int64_t zgaz3239991;
          {
            RECREATE(sail_int)(&zghz3120406);
            CONVERT_OF(sail_int, mach_int)(&zghz3120406, zVLshadowz31864);
            RECREATE(sail_int)(&zghz3120407);
            z__id(&zghz3120407, zghz3120406);
            zgaz3239991 = CONVERT_OF(mach_int, sail_int)(zghz3120407);
          }
          {
            RECREATE(sail_int)(&zghz3120405);
            CONVERT_OF(sail_int, mach_int)(&zghz3120405, zgaz3239991);
            UNDEFINED(lbits)(&zghz3120375, zghz3120405);
          }
        }
        {
          int64_t zgsz3133682;
          {    zgsz3133682 = INT64_C(0);
          }
          int64_t zgsz3133683;
          {
            {
              RECREATE(sail_int)(&zghz3120402);
              CONVERT_OF(sail_int, mach_int)(&zghz3120402, zelements);
              RECREATE(sail_int)(&zghz3120403);
              CONVERT_OF(sail_int, mach_int)(&zghz3120403, INT64_C(1));
              RECREATE(sail_int)(&zghz3120404);
              sub_int(&zghz3120404, zghz3120402, zghz3120403);
              zgsz3133683 = CONVERT_OF(mach_int, sail_int)(zghz3120404);
            }
          }
          int64_t zgsz3133684;
          {    zgsz3133684 = INT64_C(1);
          }
          {
            __label__ for_start_69507, for_end_69508;

            int64_t ze;
            ze = zgsz3133682;
            unit zgsz3133685;
          for_start_69507: ;
            {
              if ((ze > zgsz3133683)) goto for_end_69508;
              bool zgaz3239986;
              {
                RECREATE(sail_int)(&zghz3120400);
                CONVERT_OF(sail_int, mach_int)(&zghz3120400, ze);
                RECREATE(sail_int)(&zghz3120401);
                CONVERT_OF(sail_int, mach_int)(&zghz3120401, zesizze);
                zgaz3239986 = zActivePredicateElement(zghz3120372, zghz3120400, zghz3120401);
              }
              if (zgaz3239986) {
                __label__ case_69510, finish_match_69509;

                sbits zelement1;
                {
                  RECREATE(sail_int)(&zghz3120397);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120397, ze);
                  RECREATE(sail_int)(&zghz3120398);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120398, zesizze);
                  RECREATE(lbits)(&zghz3120399);
                  zElem_read(&zghz3120399, zghz3120373, zghz3120397, zghz3120398);
                  zelement1 = CONVERT_OF(sbits, lbits)(zghz3120399, true);
                }
                sbits zelement2;
                {
                  RECREATE(sail_int)(&zghz3120394);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120394, ze);
                  RECREATE(sail_int)(&zghz3120395);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120395, zesizze);
                  RECREATE(lbits)(&zghz3120396);
                  zElem_read(&zghz3120396, zghz3120374, zghz3120394, zghz3120395);
                  zelement2 = CONVERT_OF(sbits, lbits)(zghz3120396, true);
                }
                int64_t zgaz3239988;
                {
                  RECREATE(sail_int)(&zghz3120390);
                  {
                    RECREATE(lbits)(&zghz3120393);
                    CONVERT_OF(lbits, sbits)(&zghz3120393, zelement2, true);
                    sail_unsigned(&zghz3120390, zghz3120393);
                  }
                  {
                    RECREATE(sail_int)(&zghz3120391);
                    CONVERT_OF(sail_int, mach_int)(&zghz3120391, zesizze);
                    RECREATE(sail_int)(&zghz3120392);
                    min_int(&zghz3120392, zghz3120390, zghz3120391);
                    zgaz3239988 = CONVERT_OF(mach_int, sail_int)(zghz3120392);
                  }
                }
                /* Case with num_cases: 1 */
                unit zgsz3133686;
                {
                  int64_t zshift;
                  zshift = zgaz3239988;
                  sbits zgaz3239989;
                  {
                    RECREATE(lbits)(&zghz3120387);
                    CONVERT_OF(lbits, sbits)(&zghz3120387, zelement1, true);
                    RECREATE(sail_int)(&zghz3120388);
                    CONVERT_OF(sail_int, mach_int)(&zghz3120388, zshift);
                    RECREATE(lbits)(&zghz3120389);
                    arith_shiftr(&zghz3120389, zghz3120387, zghz3120388);
                    zgaz3239989 = CONVERT_OF(sbits, lbits)(zghz3120389, true);
                  }
                  {
                    RECREATE(sail_int)(&zghz3120384);
                    CONVERT_OF(sail_int, mach_int)(&zghz3120384, ze);
                    RECREATE(sail_int)(&zghz3120385);
                    CONVERT_OF(sail_int, mach_int)(&zghz3120385, zesizze);
                    RECREATE(lbits)(&zghz3120386);
                    CONVERT_OF(lbits, sbits)(&zghz3120386, zgaz3239989, true);
                    zElem_set(&zghz3120375, zghz3120375, zghz3120384, zghz3120385, zghz3120386);
                  }
                  zgsz3133686 = UNIT;
                  goto finish_match_69509;
                }
              case_69510: ;
                sail_match_failure("execute_ASR_Z_P_ZZ__");
              finish_match_69509: ;
                zgsz3133685 = zgsz3133686;
              } else {
                sbits zgaz3239990;
                {
                  RECREATE(sail_int)(&zghz3120381);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120381, ze);
                  RECREATE(sail_int)(&zghz3120382);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120382, zesizze);
                  RECREATE(lbits)(&zghz3120383);
                  zElem_read(&zghz3120383, zghz3120373, zghz3120381, zghz3120382);
                  zgaz3239990 = CONVERT_OF(sbits, lbits)(zghz3120383, true);
                }
                {
                  RECREATE(sail_int)(&zghz3120378);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120378, ze);
                  RECREATE(sail_int)(&zghz3120379);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120379, zesizze);
                  RECREATE(lbits)(&zghz3120380);
                  CONVERT_OF(lbits, sbits)(&zghz3120380, zgaz3239990, true);
                  zElem_set(&zghz3120375, zghz3120375, zghz3120378, zghz3120379, zghz3120380);
                }
                zgsz3133685 = UNIT;
              }
              ze = (ze + zgsz3133684);
              goto for_start_69507;
            }
          for_end_69508: ;
          }
          unit zgsz3133688;
          zgsz3133688 = UNIT;
        }
        {
          RECREATE(sail_int)(&zghz3120376);
          CONVERT_OF(sail_int, mach_int)(&zghz3120376, zdn);
          RECREATE(sail_int)(&zghz3120377);
          CONVERT_OF(sail_int, mach_int)(&zghz3120377, zVLshadowz31864);
          zgsz3133681 = zZ_set(zghz3120376, zghz3120377, zghz3120375);
        }
        goto finish_match_69505;
      }
    case_69506: ;
      sail_match_failure("execute_ASR_Z_P_ZZ__");
    finish_match_69505: ;
      zgsz3133679 = zgsz3133681;
      goto finish_match_69503;
    }
  case_69504: ;
    sail_match_failure("execute_ASR_Z_P_ZZ__");
  finish_match_69503: ;
    goto finish_match_69501;
  }
case_69502: ;
  sail_match_failure("execute_ASR_Z_P_ZZ__");
finish_match_69501: ;
  zcbz39670 = zgsz3133679;

end_function_69511: ;
  return zcbz39670;
end_block_exception_69512: ;

  return UNIT;
}
unit zexecute_ASRR_Z_P_ZZ__(int64_t zVL, int64_t zdn, int64_t zesizze, int64_t zg, int64_t zm)
{
  __label__ case_69568, finish_match_69567, end_function_69577, end_block_exception_69578;

  unit zcbz39674;
  {
    unit zgsz3133744;
    {
      zgsz3133744 = zCheckSVEEnabled(UNIT);
      if (have_exception) {

        goto end_block_exception_69578;
      }
    }
  }
  /* Case with num_cases: 1 */
  unit zgsz3133745;
  {
    __label__ case_69570, finish_match_69569;

    int64_t zVLshadowz31866;
    zVLshadowz31866 = zVL;
    int64_t zgaz3240024;
    {
      RECREATE(sail_int)(&zghz3120535);
      CONVERT_OF(sail_int, mach_int)(&zghz3120535, zVLshadowz31866);
      RECREATE(sail_int)(&zghz3120536);
      CONVERT_OF(sail_int, mach_int)(&zghz3120536, INT64_C(8));
      RECREATE(sail_int)(&zghz3120537);
      ediv_int(&zghz3120537, zghz3120535, zghz3120536);
      zgaz3240024 = CONVERT_OF(mach_int, sail_int)(zghz3120537);
    }
    /* Case with num_cases: 1 */
    {
      __label__ case_69572, finish_match_69571;

      int64_t zPL;
      zPL = zgaz3240024;
      int64_t zgaz3240025;
      {
        RECREATE(sail_int)(&zghz3120532);
        CONVERT_OF(sail_int, mach_int)(&zghz3120532, zVLshadowz31866);
        RECREATE(sail_int)(&zghz3120533);
        CONVERT_OF(sail_int, mach_int)(&zghz3120533, zesizze);
        RECREATE(sail_int)(&zghz3120534);
        ediv_int(&zghz3120534, zghz3120532, zghz3120533);
        zgaz3240025 = CONVERT_OF(mach_int, sail_int)(zghz3120534);
      }
      /* Case with num_cases: 1 */
      unit zgsz3133747;
      {
        int64_t zelements;
        zelements = zgaz3240025;
        RECREATE(lbits)(&zghz3120488);
        {
          RECREATE(sail_int)(&zghz3120530);
          CONVERT_OF(sail_int, mach_int)(&zghz3120530, zg);
          RECREATE(sail_int)(&zghz3120531);
          CONVERT_OF(sail_int, mach_int)(&zghz3120531, zPL);
          zP_read(&zghz3120488, zghz3120530, zghz3120531);
        }
        RECREATE(lbits)(&zghz3120489);
        {
          RECREATE(sail_int)(&zghz3120528);
          CONVERT_OF(sail_int, mach_int)(&zghz3120528, zdn);
          RECREATE(sail_int)(&zghz3120529);
          CONVERT_OF(sail_int, mach_int)(&zghz3120529, zVLshadowz31866);
          zZ_read(&zghz3120489, zghz3120528, zghz3120529);
        }
        RECREATE(lbits)(&zghz3120490);
        {
          bool zgaz3240032;
          {
            RECREATE(sail_int)(&zghz3120527);
            CONVERT_OF(sail_int, mach_int)(&zghz3120527, zesizze);
            zgaz3240032 = zAnyActiveElement(zghz3120488, zghz3120527);
          }
          if (zgaz3240032) {
            {
              RECREATE(sail_int)(&zghz3120525);
              CONVERT_OF(sail_int, mach_int)(&zghz3120525, zm);
              RECREATE(sail_int)(&zghz3120526);
              CONVERT_OF(sail_int, mach_int)(&zghz3120526, zVLshadowz31866);
              zZ_read(&zghz3120490, zghz3120525, zghz3120526);
            }
          } else {
            {
              RECREATE(sail_int)(&zghz3120524);
              CONVERT_OF(sail_int, mach_int)(&zghz3120524, zVLshadowz31866);
              zZeros(&zghz3120490, zghz3120524);
            }
          }
        }
        RECREATE(lbits)(&zghz3120491);
        {
          int64_t zgaz3240031;
          {
            RECREATE(sail_int)(&zghz3120522);
            CONVERT_OF(sail_int, mach_int)(&zghz3120522, zVLshadowz31866);
            RECREATE(sail_int)(&zghz3120523);
            z__id(&zghz3120523, zghz3120522);
            zgaz3240031 = CONVERT_OF(mach_int, sail_int)(zghz3120523);
          }
          {
            RECREATE(sail_int)(&zghz3120521);
            CONVERT_OF(sail_int, mach_int)(&zghz3120521, zgaz3240031);
            UNDEFINED(lbits)(&zghz3120491, zghz3120521);
          }
        }
        {
          int64_t zgsz3133748;
          {    zgsz3133748 = INT64_C(0);
          }
          int64_t zgsz3133749;
          {
            {
              RECREATE(sail_int)(&zghz3120518);
              CONVERT_OF(sail_int, mach_int)(&zghz3120518, zelements);
              RECREATE(sail_int)(&zghz3120519);
              CONVERT_OF(sail_int, mach_int)(&zghz3120519, INT64_C(1));
              RECREATE(sail_int)(&zghz3120520);
              sub_int(&zghz3120520, zghz3120518, zghz3120519);
              zgsz3133749 = CONVERT_OF(mach_int, sail_int)(zghz3120520);
            }
          }
          int64_t zgsz3133750;
          {    zgsz3133750 = INT64_C(1);
          }
          {
            __label__ for_start_69573, for_end_69574;

            int64_t ze;
            ze = zgsz3133748;
            unit zgsz3133751;
          for_start_69573: ;
            {
              if ((ze > zgsz3133749)) goto for_end_69574;
              bool zgaz3240026;
              {
                RECREATE(sail_int)(&zghz3120516);
                CONVERT_OF(sail_int, mach_int)(&zghz3120516, ze);
                RECREATE(sail_int)(&zghz3120517);
                CONVERT_OF(sail_int, mach_int)(&zghz3120517, zesizze);
                zgaz3240026 = zActivePredicateElement(zghz3120488, zghz3120516, zghz3120517);
              }
              if (zgaz3240026) {
                __label__ case_69576, finish_match_69575;

                sbits zelement1;
                {
                  RECREATE(sail_int)(&zghz3120513);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120513, ze);
                  RECREATE(sail_int)(&zghz3120514);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120514, zesizze);
                  RECREATE(lbits)(&zghz3120515);
                  zElem_read(&zghz3120515, zghz3120489, zghz3120513, zghz3120514);
                  zelement1 = CONVERT_OF(sbits, lbits)(zghz3120515, true);
                }
                sbits zelement2;
                {
                  RECREATE(sail_int)(&zghz3120510);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120510, ze);
                  RECREATE(sail_int)(&zghz3120511);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120511, zesizze);
                  RECREATE(lbits)(&zghz3120512);
                  zElem_read(&zghz3120512, zghz3120490, zghz3120510, zghz3120511);
                  zelement2 = CONVERT_OF(sbits, lbits)(zghz3120512, true);
                }
                int64_t zgaz3240028;
                {
                  RECREATE(sail_int)(&zghz3120506);
                  {
                    RECREATE(lbits)(&zghz3120509);
                    CONVERT_OF(lbits, sbits)(&zghz3120509, zelement1, true);
                    sail_unsigned(&zghz3120506, zghz3120509);
                  }
                  {
                    RECREATE(sail_int)(&zghz3120507);
                    CONVERT_OF(sail_int, mach_int)(&zghz3120507, zesizze);
                    RECREATE(sail_int)(&zghz3120508);
                    min_int(&zghz3120508, zghz3120506, zghz3120507);
                    zgaz3240028 = CONVERT_OF(mach_int, sail_int)(zghz3120508);
                  }
                }
                /* Case with num_cases: 1 */
                unit zgsz3133752;
                {
                  int64_t zshift;
                  zshift = zgaz3240028;
                  sbits zgaz3240029;
                  {
                    RECREATE(lbits)(&zghz3120503);
                    CONVERT_OF(lbits, sbits)(&zghz3120503, zelement2, true);
                    RECREATE(sail_int)(&zghz3120504);
                    CONVERT_OF(sail_int, mach_int)(&zghz3120504, zshift);
                    RECREATE(lbits)(&zghz3120505);
                    arith_shiftr(&zghz3120505, zghz3120503, zghz3120504);
                    zgaz3240029 = CONVERT_OF(sbits, lbits)(zghz3120505, true);
                  }
                  {
                    RECREATE(sail_int)(&zghz3120500);
                    CONVERT_OF(sail_int, mach_int)(&zghz3120500, ze);
                    RECREATE(sail_int)(&zghz3120501);
                    CONVERT_OF(sail_int, mach_int)(&zghz3120501, zesizze);
                    RECREATE(lbits)(&zghz3120502);
                    CONVERT_OF(lbits, sbits)(&zghz3120502, zgaz3240029, true);
                    zElem_set(&zghz3120491, zghz3120491, zghz3120500, zghz3120501, zghz3120502);
                  }
                  zgsz3133752 = UNIT;
                  goto finish_match_69575;
                }
              case_69576: ;
                sail_match_failure("execute_ASRR_Z_P_ZZ__");
              finish_match_69575: ;
                zgsz3133751 = zgsz3133752;
              } else {
                sbits zgaz3240030;
                {
                  RECREATE(sail_int)(&zghz3120497);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120497, ze);
                  RECREATE(sail_int)(&zghz3120498);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120498, zesizze);
                  RECREATE(lbits)(&zghz3120499);
                  zElem_read(&zghz3120499, zghz3120489, zghz3120497, zghz3120498);
                  zgaz3240030 = CONVERT_OF(sbits, lbits)(zghz3120499, true);
                }
                {
                  RECREATE(sail_int)(&zghz3120494);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120494, ze);
                  RECREATE(sail_int)(&zghz3120495);
                  CONVERT_OF(sail_int, mach_int)(&zghz3120495, zesizze);
                  RECREATE(lbits)(&zghz3120496);
                  CONVERT_OF(lbits, sbits)(&zghz3120496, zgaz3240030, true);
                  zElem_set(&zghz3120491, zghz3120491, zghz3120494, zghz3120495, zghz3120496);
                }
                zgsz3133751 = UNIT;
              }
              ze = (ze + zgsz3133750);
              goto for_start_69573;
            }
          for_end_69574: ;
          }
          unit zgsz3133754;
          zgsz3133754 = UNIT;
        }
        {
          RECREATE(sail_int)(&zghz3120492);
          CONVERT_OF(sail_int, mach_int)(&zghz3120492, zdn);
          RECREATE(sail_int)(&zghz3120493);
          CONVERT_OF(sail_int, mach_int)(&zghz3120493, zVLshadowz31866);
          zgsz3133747 = zZ_set(zghz3120492, zghz3120493, zghz3120491);
        }
        goto finish_match_69571;
      }
    case_69572: ;
      sail_match_failure("execute_ASRR_Z_P_ZZ__");
    finish_match_69571: ;
      zgsz3133745 = zgsz3133747;
      goto finish_match_69569;
    }
  case_69570: ;
    sail_match_failure("execute_ASRR_Z_P_ZZ__");
  finish_match_69569: ;
    goto finish_match_69567;
  }
case_69568: ;
  sail_match_failure("execute_ASRR_Z_P_ZZ__");
finish_match_69567: ;
  zcbz39674 = zgsz3133745;

end_function_69577: ;
  return zcbz39674;
end_block_exception_69578: ;

  return UNIT;
}
unit zexecute_ASR_Z_ZI__(int64_t zVL, int64_t zd, int64_t zesizze, int64_t zn, sail_int zshift)
{
  __label__ case_77545, finish_match_77544, end_function_77550, end_block_exception_77551;

  unit zcbz310166;
  {
    unit zgsz3142110;
    {
      zgsz3142110 = zCheckSVEEnabled(UNIT);
      if (have_exception) {

        goto end_block_exception_77551;
      }
    }
  }
  /* Case with num_cases: 1 */
  unit zgsz3142111;
  {
    __label__ case_77547, finish_match_77546;

    int64_t zVLshadowz32166;
    zVLshadowz32166 = zVL;
    int64_t zgaz3244750;
    {
      RECREATE(sail_int)(&zghz3131240);
      CONVERT_OF(sail_int, mach_int)(&zghz3131240, zVLshadowz32166);
      RECREATE(sail_int)(&zghz3131241);
      CONVERT_OF(sail_int, mach_int)(&zghz3131241, zesizze);
      RECREATE(sail_int)(&zghz3131242);
      ediv_int(&zghz3131242, zghz3131240, zghz3131241);
      zgaz3244750 = CONVERT_OF(mach_int, sail_int)(zghz3131242);
    }
    /* Case with num_cases: 1 */
    {
      int64_t zelements;
      zelements = zgaz3244750;
      RECREATE(lbits)(&zghz3131220);
      {
        RECREATE(sail_int)(&zghz3131238);
        CONVERT_OF(sail_int, mach_int)(&zghz3131238, zn);
        RECREATE(sail_int)(&zghz3131239);
        CONVERT_OF(sail_int, mach_int)(&zghz3131239, zVLshadowz32166);
        zZ_read(&zghz3131220, zghz3131238, zghz3131239);
      }
      RECREATE(lbits)(&zghz3131221);
      {
        int64_t zgaz3244752;
        {
          RECREATE(sail_int)(&zghz3131236);
          CONVERT_OF(sail_int, mach_int)(&zghz3131236, zVLshadowz32166);
          RECREATE(sail_int)(&zghz3131237);
          z__id(&zghz3131237, zghz3131236);
          zgaz3244752 = CONVERT_OF(mach_int, sail_int)(zghz3131237);
        }
        {
          RECREATE(sail_int)(&zghz3131235);
          CONVERT_OF(sail_int, mach_int)(&zghz3131235, zgaz3244752);
          UNDEFINED(lbits)(&zghz3131221, zghz3131235);
        }
      }
      {
        int64_t zgsz3142113;
        {    zgsz3142113 = INT64_C(0);
        }
        int64_t zgsz3142114;
        {
          {
            RECREATE(sail_int)(&zghz3131232);
            CONVERT_OF(sail_int, mach_int)(&zghz3131232, zelements);
            RECREATE(sail_int)(&zghz3131233);
            CONVERT_OF(sail_int, mach_int)(&zghz3131233, INT64_C(1));
            RECREATE(sail_int)(&zghz3131234);
            sub_int(&zghz3131234, zghz3131232, zghz3131233);
            zgsz3142114 = CONVERT_OF(mach_int, sail_int)(zghz3131234);
          }
        }
        int64_t zgsz3142115;
        {    zgsz3142115 = INT64_C(1);
        }
        {
          __label__ for_start_77548, for_end_77549;

          int64_t ze;
          ze = zgsz3142113;
          unit zgsz3142116;
        for_start_77548: ;
          {
            if ((ze > zgsz3142114)) goto for_end_77549;
            sbits zelement1;
            {
              RECREATE(sail_int)(&zghz3131229);
              CONVERT_OF(sail_int, mach_int)(&zghz3131229, ze);
              RECREATE(sail_int)(&zghz3131230);
              CONVERT_OF(sail_int, mach_int)(&zghz3131230, zesizze);
              RECREATE(lbits)(&zghz3131231);
              zElem_read(&zghz3131231, zghz3131220, zghz3131229, zghz3131230);
              zelement1 = CONVERT_OF(sbits, lbits)(zghz3131231, true);
            }
            sbits zgaz3244751;
            {
              RECREATE(lbits)(&zghz3131227);
              CONVERT_OF(lbits, sbits)(&zghz3131227, zelement1, true);
              RECREATE(lbits)(&zghz3131228);
              arith_shiftr(&zghz3131228, zghz3131227, zshift);
              zgaz3244751 = CONVERT_OF(sbits, lbits)(zghz3131228, true);
            }
            {
              RECREATE(sail_int)(&zghz3131224);
              CONVERT_OF(sail_int, mach_int)(&zghz3131224, ze);
              RECREATE(sail_int)(&zghz3131225);
              CONVERT_OF(sail_int, mach_int)(&zghz3131225, zesizze);
              RECREATE(lbits)(&zghz3131226);
              CONVERT_OF(lbits, sbits)(&zghz3131226, zgaz3244751, true);
              zElem_set(&zghz3131221, zghz3131221, zghz3131224, zghz3131225, zghz3131226);
            }
            zgsz3142116 = UNIT;
            ze = (ze + zgsz3142115);
            goto for_start_77548;
          }
        for_end_77549: ;
        }
        unit zgsz3142117;
        zgsz3142117 = UNIT;
      }
      {
        RECREATE(sail_int)(&zghz3131222);
        CONVERT_OF(sail_int, mach_int)(&zghz3131222, zd);
        RECREATE(sail_int)(&zghz3131223);
        CONVERT_OF(sail_int, mach_int)(&zghz3131223, zVLshadowz32166);
        zgsz3142111 = zZ_set(zghz3131222, zghz3131223, zghz3131221);
      }
      goto finish_match_77546;
    }
  case_77547: ;
    sail_match_failure("execute_ASR_Z_ZI__");
  finish_match_77546: ;
    goto finish_match_77544;
  }
case_77545: ;
  sail_match_failure("execute_ASR_Z_ZI__");
finish_match_77544: ;
  zcbz310166 = zgsz3142111;

end_function_77550: ;
  return zcbz310166;
end_block_exception_77551: ;

  return UNIT;
}
unit zexecute_ASR_Z_P_ZI__(int64_t zVL, int64_t zdn, int64_t zesizze, int64_t zg, sail_int zshift)
{
  __label__ case_77801, finish_match_77800, end_function_77808, end_block_exception_77809;

  unit zcbz310174;
  {
    unit zgsz3142371;
    {
      zgsz3142371 = zCheckSVEEnabled(UNIT);
      if (have_exception) {

        goto end_block_exception_77809;
      }
    }
  }
  /* Case with num_cases: 1 */
  unit zgsz3142372;
  {
    __label__ case_77803, finish_match_77802;

    int64_t zVLshadowz32255;
    zVLshadowz32255 = zVL;
    int64_t zgaz3244836;
    {
      RECREATE(sail_int)(&zghz3131526);
      CONVERT_OF(sail_int, mach_int)(&zghz3131526, zVLshadowz32255);
      RECREATE(sail_int)(&zghz3131527);
      CONVERT_OF(sail_int, mach_int)(&zghz3131527, zesizze);
      RECREATE(sail_int)(&zghz3131528);
      ediv_int(&zghz3131528, zghz3131526, zghz3131527);
      zgaz3244836 = CONVERT_OF(mach_int, sail_int)(zghz3131528);
    }
    /* Case with num_cases: 1 */
    {
      __label__ case_77805, finish_match_77804;

      int64_t zelements;
      zelements = zgaz3244836;
      int64_t zgaz3244837;
      {
        RECREATE(sail_int)(&zghz3131523);
        CONVERT_OF(sail_int, mach_int)(&zghz3131523, zVLshadowz32255);
        RECREATE(sail_int)(&zghz3131524);
        CONVERT_OF(sail_int, mach_int)(&zghz3131524, INT64_C(8));
        RECREATE(sail_int)(&zghz3131525);
        ediv_int(&zghz3131525, zghz3131523, zghz3131524);
        zgaz3244837 = CONVERT_OF(mach_int, sail_int)(zghz3131525);
      }
      /* Case with num_cases: 1 */
      unit zgsz3142374;
      {
        int64_t zPL;
        zPL = zgaz3244837;
        RECREATE(lbits)(&zghz3131492);
        {
          RECREATE(sail_int)(&zghz3131521);
          CONVERT_OF(sail_int, mach_int)(&zghz3131521, zdn);
          RECREATE(sail_int)(&zghz3131522);
          CONVERT_OF(sail_int, mach_int)(&zghz3131522, zVLshadowz32255);
          zZ_read(&zghz3131492, zghz3131521, zghz3131522);
        }
        RECREATE(lbits)(&zghz3131493);
        {
          RECREATE(sail_int)(&zghz3131519);
          CONVERT_OF(sail_int, mach_int)(&zghz3131519, zg);
          RECREATE(sail_int)(&zghz3131520);
          CONVERT_OF(sail_int, mach_int)(&zghz3131520, zPL);
          zP_read(&zghz3131493, zghz3131519, zghz3131520);
        }
        RECREATE(lbits)(&zghz3131494);
        {
          int64_t zgaz3244841;
          {
            RECREATE(sail_int)(&zghz3131517);
            CONVERT_OF(sail_int, mach_int)(&zghz3131517, zVLshadowz32255);
            RECREATE(sail_int)(&zghz3131518);
            z__id(&zghz3131518, zghz3131517);
            zgaz3244841 = CONVERT_OF(mach_int, sail_int)(zghz3131518);
          }
          {
            RECREATE(sail_int)(&zghz3131516);
            CONVERT_OF(sail_int, mach_int)(&zghz3131516, zgaz3244841);
            UNDEFINED(lbits)(&zghz3131494, zghz3131516);
          }
        }
        {
          int64_t zgsz3142375;
          {    zgsz3142375 = INT64_C(0);
          }
          int64_t zgsz3142376;
          {
            {
              RECREATE(sail_int)(&zghz3131513);
              CONVERT_OF(sail_int, mach_int)(&zghz3131513, zelements);
              RECREATE(sail_int)(&zghz3131514);
              CONVERT_OF(sail_int, mach_int)(&zghz3131514, INT64_C(1));
              RECREATE(sail_int)(&zghz3131515);
              sub_int(&zghz3131515, zghz3131513, zghz3131514);
              zgsz3142376 = CONVERT_OF(mach_int, sail_int)(zghz3131515);
            }
          }
          int64_t zgsz3142377;
          {    zgsz3142377 = INT64_C(1);
          }
          {
            __label__ for_start_77806, for_end_77807;

            int64_t ze;
            ze = zgsz3142375;
            unit zgsz3142378;
          for_start_77806: ;
            {
              if ((ze > zgsz3142376)) goto for_end_77807;
              sbits zelement1;
              {
                RECREATE(sail_int)(&zghz3131510);
                CONVERT_OF(sail_int, mach_int)(&zghz3131510, ze);
                RECREATE(sail_int)(&zghz3131511);
                CONVERT_OF(sail_int, mach_int)(&zghz3131511, zesizze);
                RECREATE(lbits)(&zghz3131512);
                zElem_read(&zghz3131512, zghz3131492, zghz3131510, zghz3131511);
                zelement1 = CONVERT_OF(sbits, lbits)(zghz3131512, true);
              }
              bool zgaz3244838;
              {
                RECREATE(sail_int)(&zghz3131508);
                CONVERT_OF(sail_int, mach_int)(&zghz3131508, ze);
                RECREATE(sail_int)(&zghz3131509);
                CONVERT_OF(sail_int, mach_int)(&zghz3131509, zesizze);
                zgaz3244838 = zActivePredicateElement(zghz3131493, zghz3131508, zghz3131509);
              }
              if (zgaz3244838) {
                sbits zgaz3244839;
                {
                  RECREATE(lbits)(&zghz3131506);
                  CONVERT_OF(lbits, sbits)(&zghz3131506, zelement1, true);
                  RECREATE(lbits)(&zghz3131507);
                  arith_shiftr(&zghz3131507, zghz3131506, zshift);
                  zgaz3244839 = CONVERT_OF(sbits, lbits)(zghz3131507, true);
                }
                {
                  RECREATE(sail_int)(&zghz3131503);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131503, ze);
                  RECREATE(sail_int)(&zghz3131504);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131504, zesizze);
                  RECREATE(lbits)(&zghz3131505);
                  CONVERT_OF(lbits, sbits)(&zghz3131505, zgaz3244839, true);
                  zElem_set(&zghz3131494, zghz3131494, zghz3131503, zghz3131504, zghz3131505);
                }
                zgsz3142378 = UNIT;
              } else {
                sbits zgaz3244840;
                {
                  RECREATE(sail_int)(&zghz3131500);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131500, ze);
                  RECREATE(sail_int)(&zghz3131501);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131501, zesizze);
                  RECREATE(lbits)(&zghz3131502);
                  zElem_read(&zghz3131502, zghz3131492, zghz3131500, zghz3131501);
                  zgaz3244840 = CONVERT_OF(sbits, lbits)(zghz3131502, true);
                }
                {
                  RECREATE(sail_int)(&zghz3131497);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131497, ze);
                  RECREATE(sail_int)(&zghz3131498);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131498, zesizze);
                  RECREATE(lbits)(&zghz3131499);
                  CONVERT_OF(lbits, sbits)(&zghz3131499, zgaz3244840, true);
                  zElem_set(&zghz3131494, zghz3131494, zghz3131497, zghz3131498, zghz3131499);
                }
                zgsz3142378 = UNIT;
              }
              ze = (ze + zgsz3142377);
              goto for_start_77806;
            }
          for_end_77807: ;
          }
          unit zgsz3142379;
          zgsz3142379 = UNIT;
        }
        {
          RECREATE(sail_int)(&zghz3131495);
          CONVERT_OF(sail_int, mach_int)(&zghz3131495, zdn);
          RECREATE(sail_int)(&zghz3131496);
          CONVERT_OF(sail_int, mach_int)(&zghz3131496, zVLshadowz32255);
          zgsz3142374 = zZ_set(zghz3131495, zghz3131496, zghz3131494);
        }
        goto finish_match_77804;
      }
    case_77805: ;
      sail_match_failure("execute_ASR_Z_P_ZI__");
    finish_match_77804: ;
      zgsz3142372 = zgsz3142374;
      goto finish_match_77802;
    }
  case_77803: ;
    sail_match_failure("execute_ASR_Z_P_ZI__");
  finish_match_77802: ;
    goto finish_match_77800;
  }
case_77801: ;
  sail_match_failure("execute_ASR_Z_P_ZI__");
finish_match_77800: ;
  zcbz310174 = zgsz3142372;

end_function_77808: ;
  return zcbz310174;
end_block_exception_77809: ;

  return UNIT;
}
unit zexecute_ASR_Z_ZW__(int64_t zVL, int64_t zd, int64_t zesizze, int64_t zm, int64_t zn)
{
  __label__ case_77931, finish_match_77930, end_function_77940, end_block_exception_77941;

  unit zcbz310180;
  {
    unit zgsz3142504;
    {
      zgsz3142504 = zCheckSVEEnabled(UNIT);
      if (have_exception) {

        goto end_block_exception_77941;
      }
    }
  }
  /* Case with num_cases: 1 */
  unit zgsz3142505;
  {
    __label__ case_77933, finish_match_77932;

    int64_t zVLshadowz32279;
    zVLshadowz32279 = zVL;
    int64_t zgaz3244899;
    {
      RECREATE(sail_int)(&zghz3131703);
      CONVERT_OF(sail_int, mach_int)(&zghz3131703, zVLshadowz32279);
      RECREATE(sail_int)(&zghz3131704);
      CONVERT_OF(sail_int, mach_int)(&zghz3131704, INT64_C(8));
      RECREATE(sail_int)(&zghz3131705);
      ediv_int(&zghz3131705, zghz3131703, zghz3131704);
      zgaz3244899 = CONVERT_OF(mach_int, sail_int)(zghz3131705);
    }
    /* Case with num_cases: 1 */
    {
      __label__ case_77935, finish_match_77934;

      int64_t zPL;
      zPL = zgaz3244899;
      int64_t zgaz3244900;
      {
        RECREATE(sail_int)(&zghz3131700);
        CONVERT_OF(sail_int, mach_int)(&zghz3131700, zVLshadowz32279);
        RECREATE(sail_int)(&zghz3131701);
        CONVERT_OF(sail_int, mach_int)(&zghz3131701, zesizze);
        RECREATE(sail_int)(&zghz3131702);
        ediv_int(&zghz3131702, zghz3131700, zghz3131701);
        zgaz3244900 = CONVERT_OF(mach_int, sail_int)(zghz3131702);
      }
      /* Case with num_cases: 1 */
      unit zgsz3142507;
      {
        int64_t zelements;
        zelements = zgaz3244900;
        RECREATE(lbits)(&zghz3131663);
        {
          RECREATE(sail_int)(&zghz3131698);
          CONVERT_OF(sail_int, mach_int)(&zghz3131698, zn);
          RECREATE(sail_int)(&zghz3131699);
          CONVERT_OF(sail_int, mach_int)(&zghz3131699, zVLshadowz32279);
          zZ_read(&zghz3131663, zghz3131698, zghz3131699);
        }
        RECREATE(lbits)(&zghz3131664);
        {
          RECREATE(sail_int)(&zghz3131696);
          CONVERT_OF(sail_int, mach_int)(&zghz3131696, zm);
          RECREATE(sail_int)(&zghz3131697);
          CONVERT_OF(sail_int, mach_int)(&zghz3131697, zVLshadowz32279);
          zZ_read(&zghz3131664, zghz3131696, zghz3131697);
        }
        RECREATE(lbits)(&zghz3131665);
        {
          int64_t zgaz3244906;
          {
            RECREATE(sail_int)(&zghz3131694);
            CONVERT_OF(sail_int, mach_int)(&zghz3131694, zVLshadowz32279);
            RECREATE(sail_int)(&zghz3131695);
            z__id(&zghz3131695, zghz3131694);
            zgaz3244906 = CONVERT_OF(mach_int, sail_int)(zghz3131695);
          }
          {
            RECREATE(sail_int)(&zghz3131693);
            CONVERT_OF(sail_int, mach_int)(&zghz3131693, zgaz3244906);
            UNDEFINED(lbits)(&zghz3131665, zghz3131693);
          }
        }
        {
          int64_t zgsz3142508;
          {    zgsz3142508 = INT64_C(0);
          }
          int64_t zgsz3142509;
          {
            {
              RECREATE(sail_int)(&zghz3131690);
              CONVERT_OF(sail_int, mach_int)(&zghz3131690, zelements);
              RECREATE(sail_int)(&zghz3131691);
              CONVERT_OF(sail_int, mach_int)(&zghz3131691, INT64_C(1));
              RECREATE(sail_int)(&zghz3131692);
              sub_int(&zghz3131692, zghz3131690, zghz3131691);
              zgsz3142509 = CONVERT_OF(mach_int, sail_int)(zghz3131692);
            }
          }
          int64_t zgsz3142510;
          {    zgsz3142510 = INT64_C(1);
          }
          {
            __label__ for_start_77936, for_end_77937;

            int64_t ze;
            ze = zgsz3142508;
            unit zgsz3142513;
          for_start_77936: ;
            {
              __label__ case_77939, finish_match_77938;

              if ((ze > zgsz3142509)) goto for_end_77937;
              sbits zelement1;
              {
                RECREATE(sail_int)(&zghz3131687);
                CONVERT_OF(sail_int, mach_int)(&zghz3131687, ze);
                RECREATE(sail_int)(&zghz3131688);
                CONVERT_OF(sail_int, mach_int)(&zghz3131688, zesizze);
                RECREATE(lbits)(&zghz3131689);
                zElem_read(&zghz3131689, zghz3131663, zghz3131687, zghz3131688);
                zelement1 = CONVERT_OF(sbits, lbits)(zghz3131689, true);
              }
              uint64_t zelement2;
              {
                int64_t zgaz3244905;
                {
                  int64_t zgaz3244904;
                  {
                    RECREATE(sail_int)(&zghz3131684);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131684, ze);
                    RECREATE(sail_int)(&zghz3131685);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131685, zesizze);
                    RECREATE(sail_int)(&zghz3131686);
                    mult_int(&zghz3131686, zghz3131684, zghz3131685);
                    zgaz3244904 = CONVERT_OF(mach_int, sail_int)(zghz3131686);
                  }
                  {
                    RECREATE(sail_int)(&zghz3131681);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131681, zgaz3244904);
                    RECREATE(sail_int)(&zghz3131682);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131682, INT64_C(64));
                    RECREATE(sail_int)(&zghz3131683);
                    ediv_int(&zghz3131683, zghz3131681, zghz3131682);
                    zgaz3244905 = CONVERT_OF(mach_int, sail_int)(zghz3131683);
                  }
                }
                {
                  RECREATE(sail_int)(&zghz3131678);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131678, zgaz3244905);
                  RECREATE(sail_int)(&zghz3131679);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131679, INT64_C(64));
                  RECREATE(lbits)(&zghz3131680);
                  zElem_read(&zghz3131680, zghz3131664, zghz3131678, zghz3131679);
                  zelement2 = CONVERT_OF(fbits, lbits)(zghz3131680, true);
                }
              }
              int64_t zgaz3244902;
              {
                RECREATE(sail_int)(&zghz3131674);
                {
                  RECREATE(lbits)(&zghz3131677);
                  CONVERT_OF(lbits, fbits)(&zghz3131677, zelement2, UINT64_C(64) , true);
                  sail_unsigned(&zghz3131674, zghz3131677);
                }
                {
                  RECREATE(sail_int)(&zghz3131675);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131675, zesizze);
                  RECREATE(sail_int)(&zghz3131676);
                  min_int(&zghz3131676, zghz3131674, zghz3131675);
                  zgaz3244902 = CONVERT_OF(mach_int, sail_int)(zghz3131676);
                }
              }
              /* Case with num_cases: 1 */
              {
                int64_t zshift;
                zshift = zgaz3244902;
                sbits zgaz3244903;
                {
                  RECREATE(lbits)(&zghz3131671);
                  CONVERT_OF(lbits, sbits)(&zghz3131671, zelement1, true);
                  RECREATE(sail_int)(&zghz3131672);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131672, zshift);
                  RECREATE(lbits)(&zghz3131673);
                  arith_shiftr(&zghz3131673, zghz3131671, zghz3131672);
                  zgaz3244903 = CONVERT_OF(sbits, lbits)(zghz3131673, true);
                }
                {
                  RECREATE(sail_int)(&zghz3131668);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131668, ze);
                  RECREATE(sail_int)(&zghz3131669);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131669, zesizze);
                  RECREATE(lbits)(&zghz3131670);
                  CONVERT_OF(lbits, sbits)(&zghz3131670, zgaz3244903, true);
                  zElem_set(&zghz3131665, zghz3131665, zghz3131668, zghz3131669, zghz3131670);
                }
                zgsz3142513 = UNIT;
                goto finish_match_77938;
              }
            case_77939: ;
              sail_match_failure("execute_ASR_Z_ZW__");
            finish_match_77938: ;
              ze = (ze + zgsz3142510);
              goto for_start_77936;
            }
          for_end_77937: ;
          }
          unit zgsz3142514;
          zgsz3142514 = UNIT;
        }
        {
          RECREATE(sail_int)(&zghz3131666);
          CONVERT_OF(sail_int, mach_int)(&zghz3131666, zd);
          RECREATE(sail_int)(&zghz3131667);
          CONVERT_OF(sail_int, mach_int)(&zghz3131667, zVLshadowz32279);
          zgsz3142507 = zZ_set(zghz3131666, zghz3131667, zghz3131665);
        }
        goto finish_match_77934;
      }
    case_77935: ;
      sail_match_failure("execute_ASR_Z_ZW__");
    finish_match_77934: ;
      zgsz3142505 = zgsz3142507;
      goto finish_match_77932;
    }
  case_77933: ;
    sail_match_failure("execute_ASR_Z_ZW__");
  finish_match_77932: ;
    goto finish_match_77930;
  }
case_77931: ;
  sail_match_failure("execute_ASR_Z_ZW__");
finish_match_77930: ;
  zcbz310180 = zgsz3142505;

end_function_77940: ;
  return zcbz310180;
end_block_exception_77941: ;

  return UNIT;
}
unit zexecute_ASR_Z_P_ZW__(int64_t zVL, int64_t zdn, int64_t zesizze, int64_t zg, int64_t zm)
{
  __label__ case_78030, finish_match_78029, end_function_78039, end_block_exception_78040;

  unit zcbz310186;
  {
    unit zgsz3142606;
    {
      zgsz3142606 = zCheckSVEEnabled(UNIT);
      if (have_exception) {

        goto end_block_exception_78040;
      }
    }
  }
  /* Case with num_cases: 1 */
  unit zgsz3142607;
  {
    __label__ case_78032, finish_match_78031;

    int64_t zVLshadowz32282;
    zVLshadowz32282 = zVL;
    int64_t zgaz3244968;
    {
      RECREATE(sail_int)(&zghz3131895);
      CONVERT_OF(sail_int, mach_int)(&zghz3131895, zVLshadowz32282);
      RECREATE(sail_int)(&zghz3131896);
      CONVERT_OF(sail_int, mach_int)(&zghz3131896, INT64_C(8));
      RECREATE(sail_int)(&zghz3131897);
      ediv_int(&zghz3131897, zghz3131895, zghz3131896);
      zgaz3244968 = CONVERT_OF(mach_int, sail_int)(zghz3131897);
    }
    /* Case with num_cases: 1 */
    {
      __label__ case_78034, finish_match_78033;

      int64_t zPL;
      zPL = zgaz3244968;
      int64_t zgaz3244969;
      {
        RECREATE(sail_int)(&zghz3131892);
        CONVERT_OF(sail_int, mach_int)(&zghz3131892, zVLshadowz32282);
        RECREATE(sail_int)(&zghz3131893);
        CONVERT_OF(sail_int, mach_int)(&zghz3131893, zesizze);
        RECREATE(sail_int)(&zghz3131894);
        ediv_int(&zghz3131894, zghz3131892, zghz3131893);
        zgaz3244969 = CONVERT_OF(mach_int, sail_int)(zghz3131894);
      }
      /* Case with num_cases: 1 */
      unit zgsz3142609;
      {
        int64_t zelements;
        zelements = zgaz3244969;
        RECREATE(lbits)(&zghz3131842);
        {
          RECREATE(sail_int)(&zghz3131890);
          CONVERT_OF(sail_int, mach_int)(&zghz3131890, zg);
          RECREATE(sail_int)(&zghz3131891);
          CONVERT_OF(sail_int, mach_int)(&zghz3131891, zPL);
          zP_read(&zghz3131842, zghz3131890, zghz3131891);
        }
        RECREATE(lbits)(&zghz3131843);
        {
          RECREATE(sail_int)(&zghz3131888);
          CONVERT_OF(sail_int, mach_int)(&zghz3131888, zdn);
          RECREATE(sail_int)(&zghz3131889);
          CONVERT_OF(sail_int, mach_int)(&zghz3131889, zVLshadowz32282);
          zZ_read(&zghz3131843, zghz3131888, zghz3131889);
        }
        RECREATE(lbits)(&zghz3131844);
        {
          bool zgaz3244978;
          {
            RECREATE(sail_int)(&zghz3131887);
            CONVERT_OF(sail_int, mach_int)(&zghz3131887, zesizze);
            zgaz3244978 = zAnyActiveElement(zghz3131842, zghz3131887);
          }
          if (zgaz3244978) {
            {
              RECREATE(sail_int)(&zghz3131885);
              CONVERT_OF(sail_int, mach_int)(&zghz3131885, zm);
              RECREATE(sail_int)(&zghz3131886);
              CONVERT_OF(sail_int, mach_int)(&zghz3131886, zVLshadowz32282);
              zZ_read(&zghz3131844, zghz3131885, zghz3131886);
            }
          } else {
            {
              RECREATE(sail_int)(&zghz3131884);
              CONVERT_OF(sail_int, mach_int)(&zghz3131884, zVLshadowz32282);
              zZeros(&zghz3131844, zghz3131884);
            }
          }
        }
        RECREATE(lbits)(&zghz3131845);
        {
          int64_t zgaz3244977;
          {
            RECREATE(sail_int)(&zghz3131882);
            CONVERT_OF(sail_int, mach_int)(&zghz3131882, zVLshadowz32282);
            RECREATE(sail_int)(&zghz3131883);
            z__id(&zghz3131883, zghz3131882);
            zgaz3244977 = CONVERT_OF(mach_int, sail_int)(zghz3131883);
          }
          {
            RECREATE(sail_int)(&zghz3131881);
            CONVERT_OF(sail_int, mach_int)(&zghz3131881, zgaz3244977);
            UNDEFINED(lbits)(&zghz3131845, zghz3131881);
          }
        }
        {
          int64_t zgsz3142610;
          {    zgsz3142610 = INT64_C(0);
          }
          int64_t zgsz3142611;
          {
            {
              RECREATE(sail_int)(&zghz3131878);
              CONVERT_OF(sail_int, mach_int)(&zghz3131878, zelements);
              RECREATE(sail_int)(&zghz3131879);
              CONVERT_OF(sail_int, mach_int)(&zghz3131879, INT64_C(1));
              RECREATE(sail_int)(&zghz3131880);
              sub_int(&zghz3131880, zghz3131878, zghz3131879);
              zgsz3142611 = CONVERT_OF(mach_int, sail_int)(zghz3131880);
            }
          }
          int64_t zgsz3142612;
          {    zgsz3142612 = INT64_C(1);
          }
          {
            __label__ for_start_78035, for_end_78036;

            int64_t ze;
            ze = zgsz3142610;
            unit zgsz3142613;
          for_start_78035: ;
            {
              if ((ze > zgsz3142611)) goto for_end_78036;
              bool zgaz3244970;
              {
                RECREATE(sail_int)(&zghz3131876);
                CONVERT_OF(sail_int, mach_int)(&zghz3131876, ze);
                RECREATE(sail_int)(&zghz3131877);
                CONVERT_OF(sail_int, mach_int)(&zghz3131877, zesizze);
                zgaz3244970 = zActivePredicateElement(zghz3131842, zghz3131876, zghz3131877);
              }
              if (zgaz3244970) {
                __label__ case_78038, finish_match_78037;

                sbits zelement1;
                {
                  RECREATE(sail_int)(&zghz3131873);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131873, ze);
                  RECREATE(sail_int)(&zghz3131874);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131874, zesizze);
                  RECREATE(lbits)(&zghz3131875);
                  zElem_read(&zghz3131875, zghz3131843, zghz3131873, zghz3131874);
                  zelement1 = CONVERT_OF(sbits, lbits)(zghz3131875, true);
                }
                uint64_t zelement2;
                {
                  int64_t zgaz3244975;
                  {
                    int64_t zgaz3244974;
                    {
                      RECREATE(sail_int)(&zghz3131870);
                      CONVERT_OF(sail_int, mach_int)(&zghz3131870, ze);
                      RECREATE(sail_int)(&zghz3131871);
                      CONVERT_OF(sail_int, mach_int)(&zghz3131871, zesizze);
                      RECREATE(sail_int)(&zghz3131872);
                      mult_int(&zghz3131872, zghz3131870, zghz3131871);
                      zgaz3244974 = CONVERT_OF(mach_int, sail_int)(zghz3131872);
                    }
                    {
                      RECREATE(sail_int)(&zghz3131867);
                      CONVERT_OF(sail_int, mach_int)(&zghz3131867, zgaz3244974);
                      RECREATE(sail_int)(&zghz3131868);
                      CONVERT_OF(sail_int, mach_int)(&zghz3131868, INT64_C(64));
                      RECREATE(sail_int)(&zghz3131869);
                      ediv_int(&zghz3131869, zghz3131867, zghz3131868);
                      zgaz3244975 = CONVERT_OF(mach_int, sail_int)(zghz3131869);
                    }
                  }
                  {
                    RECREATE(sail_int)(&zghz3131864);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131864, zgaz3244975);
                    RECREATE(sail_int)(&zghz3131865);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131865, INT64_C(64));
                    RECREATE(lbits)(&zghz3131866);
                    zElem_read(&zghz3131866, zghz3131844, zghz3131864, zghz3131865);
                    zelement2 = CONVERT_OF(fbits, lbits)(zghz3131866, true);
                  }
                }
                int64_t zgaz3244972;
                {
                  RECREATE(sail_int)(&zghz3131860);
                  {
                    RECREATE(lbits)(&zghz3131863);
                    CONVERT_OF(lbits, fbits)(&zghz3131863, zelement2, UINT64_C(64) , true);
                    sail_unsigned(&zghz3131860, zghz3131863);
                  }
                  {
                    RECREATE(sail_int)(&zghz3131861);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131861, zesizze);
                    RECREATE(sail_int)(&zghz3131862);
                    min_int(&zghz3131862, zghz3131860, zghz3131861);
                    zgaz3244972 = CONVERT_OF(mach_int, sail_int)(zghz3131862);
                  }
                }
                /* Case with num_cases: 1 */
                unit zgsz3142614;
                {
                  int64_t zshift;
                  zshift = zgaz3244972;
                  sbits zgaz3244973;
                  {
                    RECREATE(lbits)(&zghz3131857);
                    CONVERT_OF(lbits, sbits)(&zghz3131857, zelement1, true);
                    RECREATE(sail_int)(&zghz3131858);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131858, zshift);
                    RECREATE(lbits)(&zghz3131859);
                    arith_shiftr(&zghz3131859, zghz3131857, zghz3131858);
                    zgaz3244973 = CONVERT_OF(sbits, lbits)(zghz3131859, true);
                  }
                  {
                    RECREATE(sail_int)(&zghz3131854);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131854, ze);
                    RECREATE(sail_int)(&zghz3131855);
                    CONVERT_OF(sail_int, mach_int)(&zghz3131855, zesizze);
                    RECREATE(lbits)(&zghz3131856);
                    CONVERT_OF(lbits, sbits)(&zghz3131856, zgaz3244973, true);
                    zElem_set(&zghz3131845, zghz3131845, zghz3131854, zghz3131855, zghz3131856);
                  }
                  zgsz3142614 = UNIT;
                  goto finish_match_78037;
                }
              case_78038: ;
                sail_match_failure("execute_ASR_Z_P_ZW__");
              finish_match_78037: ;
                zgsz3142613 = zgsz3142614;
              } else {
                sbits zgaz3244976;
                {
                  RECREATE(sail_int)(&zghz3131851);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131851, ze);
                  RECREATE(sail_int)(&zghz3131852);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131852, zesizze);
                  RECREATE(lbits)(&zghz3131853);
                  zElem_read(&zghz3131853, zghz3131843, zghz3131851, zghz3131852);
                  zgaz3244976 = CONVERT_OF(sbits, lbits)(zghz3131853, true);
                }
                {
                  RECREATE(sail_int)(&zghz3131848);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131848, ze);
                  RECREATE(sail_int)(&zghz3131849);
                  CONVERT_OF(sail_int, mach_int)(&zghz3131849, zesizze);
                  RECREATE(lbits)(&zghz3131850);
                  CONVERT_OF(lbits, sbits)(&zghz3131850, zgaz3244976, true);
                  zElem_set(&zghz3131845, zghz3131845, zghz3131848, zghz3131849, zghz3131850);
                }
                zgsz3142613 = UNIT;
              }
              ze = (ze + zgsz3142612);
              goto for_start_78035;
            }
          for_end_78036: ;
          }
          unit zgsz3142616;
          zgsz3142616 = UNIT;
        }
        {
          RECREATE(sail_int)(&zghz3131846);
          CONVERT_OF(sail_int, mach_int)(&zghz3131846, zdn);
          RECREATE(sail_int)(&zghz3131847);
          CONVERT_OF(sail_int, mach_int)(&zghz3131847, zVLshadowz32282);
          zgsz3142609 = zZ_set(zghz3131846, zghz3131847, zghz3131845);
        }
        goto finish_match_78033;
      }
    case_78034: ;
      sail_match_failure("execute_ASR_Z_P_ZW__");
    finish_match_78033: ;
      zgsz3142607 = zgsz3142609;
      goto finish_match_78031;
    }
  case_78032: ;
    sail_match_failure("execute_ASR_Z_P_ZW__");
  finish_match_78031: ;
    goto finish_match_78029;
  }
case_78030: ;
  sail_match_failure("execute_ASR_Z_P_ZW__");
finish_match_78029: ;
  zcbz310186 = zgsz3142607;

end_function_78039: ;
  return zcbz310186;
end_block_exception_78040: ;

  return UNIT;
}
