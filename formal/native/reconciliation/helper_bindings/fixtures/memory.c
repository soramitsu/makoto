unit zMem_read__2(bool zaligned, unit zgsz32)
{
  bool zgaz33;
  if (zexclusive) {
    zgaz33 = true;
  } else {
    if (zaligned) {
      zgaz33 = false;
    } else {
      sail_assert(zgaz33, "src/v8_base.sail:5000.4-5000.40");
    }
  }
  return UNIT;
}
