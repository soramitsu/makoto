struct zexception *current_exception;

lbits zghz31;
sail_int zghz32;
struct zpair zghz33;
bool zghz34;

void startup_zFirst(void)
{  CREATE(lbits)(&zghz31);
  CREATE(sail_int)(&zghz32);
}

unit zFirst(unit zgsz31)
{
  zghz34 = true;
  return UNIT;
}

void finish_zFirst(void)
{  KILL(sail_int)(&zghz32);
  KILL(lbits)(&zghz31);
}

unit zSecond(unit zgsz31)
{
  return UNIT;
}

void model_init(void)
{
  setup_rts();
  current_exception = sail_new(struct zexception);
  CREATE(zexception)(current_exception);
  throw_location = sail_new(sail_string);
  CREATE(sail_string)(throw_location);
  startup_zFirst();
  startup_zOther();
  create_letbind_72();
  zinitialize(UNIT);
}

void model_fini(void)
{
  KILL(sail_int)(&zcount);
  kill_letbind_72();
  finish_zFirst();
  finish_zOther();
  sail_done();
}
