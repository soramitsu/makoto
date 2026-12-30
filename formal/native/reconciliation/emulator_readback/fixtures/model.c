unit zsail_translation_start(struct zTranslationStartInfo zgsz37)
{
  __label__ end_function_9, end_block_exception_10;
  unit zcbz38;
  zcbz38 = UNIT;
end_function_9: ;
  return zcbz38;
end_block_exception_10: ;
  return UNIT;
}
unit zstart_translation(struct zTranslationStartInfo ztsi)
{
  __label__ end_function_12, end_block_exception_13;
  unit zcbz311;
  zcbz311 = zsail_translation_start(ztsi);
end_function_12: ;
  return zcbz311;
end_block_exception_13: ;
  return UNIT;
}
unit zsail_translation_end(struct zAddressDescriptor zgsz341)
{
  __label__ end_function_43, end_block_exception_44;
  unit zcbz342;
  zcbz342 = UNIT;
end_function_43: ;
  return zcbz342;
end_block_exception_44: ;
  return UNIT;
}
unit zend_translation(struct zAddressDescriptor zdesc)
{
  __label__ end_function_46, end_block_exception_47;
  unit zcbz345;
  zcbz345 = zsail_translation_end(zdesc);
end_function_46: ;
  return zcbz345;
end_block_exception_47: ;
  return UNIT;
}
