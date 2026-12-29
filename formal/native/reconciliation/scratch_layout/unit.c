
unit zalpha(uint64_t);

sail_int zghz10;
lbits zghz11;
struct zFPCRType zghz12;

void startup_zalpha(void)
{
  CREATE(sail_int)(&zghz10);
  CREATE(lbits)(&zghz11);
}

unit zalpha(uint64_t n)
{
  struct zFPCRType zghz12;
  return UNIT;
}

void finish_zalpha(void)
{
  KILL(lbits)(&zghz11);
  KILL(sail_int)(&zghz10);
}

unit zbeta(uint64_t);

sail_int zghz20;
lbits zghz21;
struct zAccessDescriptor zghz22;

void startup_zbeta(void)
{
  CREATE(sail_int)(&zghz20);
  CREATE(lbits)(&zghz21);
}

unit zbeta(uint64_t n)
{
  struct zAccessDescriptor zghz22;
  return UNIT;
}

void finish_zbeta(void)
{
  KILL(lbits)(&zghz21);
  KILL(sail_int)(&zghz20);
}

void model_init(void)
{
  startup_zalpha();
  startup_zbeta();
}

void model_fini(void)
{
  finish_zbeta();
  finish_zalpha();
}
