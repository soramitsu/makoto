uint64_t zExtendReg(enum zExtendType zexttype, unit zgsz31)
{
  __label__ case_1, case_2, case_3, case_4, case_5, case_6, case_7, case_16652, finish_match_16644;

  uint64_t zcbz31;
  { if ((zExtendType_SXTB != zexttype)) goto case_1; zcbz31 = UINT64_C(1); goto finish_match_16644; }
case_1: ;
  { if ((zExtendType_SXTH != zexttype)) goto case_2; zcbz31 = UINT64_C(2); goto finish_match_16644; }
case_2: ;
  { if ((zExtendType_SXTW != zexttype)) goto case_3; zcbz31 = UINT64_C(3); goto finish_match_16644; }
case_3: ;
  { if ((zExtendType_SXTX != zexttype)) goto case_4; zcbz31 = UINT64_C(4); goto finish_match_16644; }
case_4: ;
  { if ((zExtendType_UXTB != zexttype)) goto case_5; zcbz31 = UINT64_C(5); goto finish_match_16644; }
case_5: ;
  { if ((zExtendType_UXTH != zexttype)) goto case_6; zcbz31 = UINT64_C(6); goto finish_match_16644; }
case_6: ;
  { if ((zExtendType_UXTW != zexttype)) goto case_7; zcbz31 = UINT64_C(7); goto finish_match_16644; }
case_7: ;
  { if ((zExtendType_UXTX != zexttype)) goto case_16652; zcbz31 = UINT64_C(8); goto finish_match_16644; }
case_16652: ;
  sail_match_failure("ExtendReg");
finish_match_16644: ;
  return zcbz31;
}
