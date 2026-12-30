bool zBranchRecordAllowed(uint64_t zel, unit zgsz31)
{
  __label__ case_2914, finish_match_3, cleanup_4, end_cleanup_5, end_function_6;

  bool zcbz31;
  {
    zcbz31 = true;
    goto cleanup_4;
    goto finish_match_3;
    goto end_cleanup_5;
  cleanup_4: ;
    goto end_function_6;
  end_cleanup_5: ;
  }
case_2914: ;
  sail_match_failure("BranchRecordAllowed");
finish_match_3: ;
end_function_6: ;
  return zcbz31;
}
