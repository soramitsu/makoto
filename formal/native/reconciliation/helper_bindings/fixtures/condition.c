bool zConditionHolds(uint64_t zcond, unit zgsz31)
{
  __label__ case_10, finish_match_9, case_5347, cleanup_11, end_function_12;

  bool zcbz34;
  bool zgaz35;
  bool zgaz36;
  {
    if ((zcond != UINT64_C(0))) goto case_10;
    zgaz35 = zPSTATE.zZ;
    goto finish_match_9;
  }
case_10: ;
  {
    zghz37 = zcond;
    zgaz35 = false;
    goto finish_match_9;
  }
case_5347: ;
  sail_match_failure("ConditionHolds");
finish_match_9: ;
  zgaz36 = zgaz35;
  zcbz34 = zgaz36;
  goto cleanup_11;
cleanup_11: ;
  goto end_function_12;
end_function_12: ;
  return zcbz34;
}
