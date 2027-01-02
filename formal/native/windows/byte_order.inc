/* Generated from byte_order.mkt by byte_order.sh --emit. */
typedef _Bool m_bool; typedef uint8_t m_u8; typedef uint32_t m_u32;
typedef uint64_t m_u64, m_usize;
typedef struct { const m_u8 *data; m_usize len; } m_slice;
#define LIT(s) ((m_slice){(const m_u8 *)(s),sizeof(s)-1})
static void check(m_bool b){if(!b){fputs("Makoto runtime check failed\n",stderr);exit(101);}}
static m_u64 add(m_u64 a,m_u64 b,m_u64 max){check(b<=max && a<=max-b);return a+b;}
typedef uint16_t m_u16;typedef int32_t m_i32;typedef __int128 m_int;
static m_u64 shl(m_u64 a,m_u32 b,m_u64 max){check(b<(max==255?8:max==65535?16:max==UINT32_MAX?32:64) && a<=(max>>b));return a<<b;}
static m_u64 shr(m_u64 a,m_u32 b,m_u64 max){check(b<(max==255?8:max==65535?16:max==UINT32_MAX?32:64));return a>>b;}
static void f_print_bytes(m_slice s){check(fwrite(s.data,1,s.len,stdout)==s.len);}
static void f_print_str(m_slice s){f_print_bytes(s);}
static void f_print_uint(m_u64 n){check(printf("%llu",(unsigned long long)n)>=0);}
static void f_println(void){check(putchar(10)!=EOF && fflush(stdout)==0);}
m_u64 f_260_probe(m_u64 v_high, m_u64 v_w, m_u64 v_x, m_u64 v_y, m_u64 v_z) {
m_u64 t340_345 = v_high;
m_u64 t348_350 = v_w;
m_u32 t353_355 = 24ULL;
m_u64 t348_355 = shl(t348_350,t353_355,UINT64_MAX);
m_u64 t347_357 = t348_355;
m_u64 t340_357 = t340_345|t347_357;
m_u64 t360_362 = v_x;
m_u32 t365_367 = 16ULL;
m_u64 t360_367 = shl(t360_362,t365_367,UINT64_MAX);
m_u64 t359_369 = t360_367;
m_u64 t340_369 = t340_357|t359_369;
m_u64 t372_374 = v_y;
m_u32 t377_378 = 8ULL;
m_u64 t372_378 = shl(t372_374,t377_378,UINT64_MAX);
m_u64 t371_380 = t372_378;
m_u64 t340_380 = t340_369|t371_380;
m_u64 t382_383 = v_z;
m_u64 t340_383 = t340_380|t382_383;
m_u64 v_arg = t340_383;
m_u64 t405_407 = v_z;
m_u32 t410_412 = 24ULL;
m_u64 t405_412 = shl(t405_407,t410_412,UINT64_MAX);
m_u64 t404_414 = t405_412;
m_u64 t417_419 = v_y;
m_u32 t422_424 = 16ULL;
m_u64 t417_424 = shl(t417_419,t422_424,UINT64_MAX);
m_u64 t416_426 = t417_424;
m_u64 t404_426 = t404_414|t416_426;
m_u64 t429_431 = v_x;
m_u32 t434_435 = 8ULL;
m_u64 t429_435 = shl(t429_431,t434_435,UINT64_MAX);
m_u64 t428_437 = t429_435;
m_u64 t404_437 = t404_426|t428_437;
m_u64 t439_440 = v_w;
m_u64 t404_440 = t404_437|t439_440;
m_u64 v_expected = t404_440;
m_u64 t467_470 = v_arg;
m_u64 t459_471 = reverse(t467_470);
m_u64 v_actual = t459_471;
m_u64 t480_487 = v_actual;
m_u64 t490_499 = v_expected;
m_bool t480_499 = (m_int)t480_487!=(m_int)t490_499;
if (t480_499) {
m_slice t519_551 = LIT("byte order mismatch for input ");
f_print_str(t519_551);
m_u64 t573_576 = v_arg;
f_print_uint(t573_576);
f_println();
} else {
}
m_u64 t615_622 = v_actual;
m_u64 t625_633 = v_expected;
m_bool t615_633 = (m_int)t615_622==(m_int)t625_633;
check(t615_633);
m_u64 t639_641 = 1ULL;
return t639_641;
}
void f_main(void) {
m_u64 t685_689 = 0ULL;
m_u64 v_checks = t685_689;
{
m_u64 t707_711 = 0ULL;
m_u64 t713_719 = 65536ULL;
for(m_u64 v_port=t707_711;;v_port++){
if(v_port>=t713_719)break;
m_u64 t737_742 = v_port;
m_u32 t745_746 = 8ULL;
m_u64 t737_746 = shr(t737_742,t745_746,UINT64_MAX);
m_u64 v_a = t737_746;
m_u64 t764_769 = v_port;
m_u64 t771_774 = 255ULL;
m_u64 t764_774 = t764_769&t771_774;
m_u64 v_b = t764_774;
m_u64 t795_817 = 18410715276690587648ULL;
m_u64 t820_822 = v_b;
m_u32 t825_827 = 40ULL;
m_u64 t820_827 = shl(t820_822,t825_827,UINT64_MAX);
m_u64 t819_829 = t820_827;
m_u64 t795_829 = t795_817|t819_829;
m_u64 t832_834 = v_a;
m_u32 t837_839 = 32ULL;
m_u64 t832_839 = shl(t832_834,t837_839,UINT64_MAX);
m_u64 t831_840 = t832_839;
m_u64 t795_840 = t795_829|t831_840;
m_u64 v_high = t795_840;
m_u64 t850_857 = v_checks;
m_u64 t866_870 = v_high;
m_u64 t872_873 = v_a;
m_u64 t875_876 = v_b;
m_u64 t878_880 = v_a;
m_u64 t882_885 = 255ULL;
m_u64 t878_885 = t878_880^t882_885;
m_u64 t887_889 = v_b;
m_u64 t891_894 = 255ULL;
m_u64 t887_894 = t887_889^t891_894;
m_u64 t860_895 = f_260_probe(t866_870,t872_873,t875_876,t878_885,t887_894);
v_checks = add(t850_857,t860_895,UINT64_MAX);
m_u64 t905_912 = v_checks;
m_u64 t921_925 = v_high;
m_u64 t927_928 = 0ULL;
m_u64 t930_931 = 0ULL;
m_u64 t933_934 = v_a;
m_u64 t936_937 = v_b;
m_u64 t915_938 = f_260_probe(t921_925,t927_928,t930_931,t933_934,t936_937);
v_checks = add(t905_912,t915_938,UINT64_MAX);
m_u64 t948_955 = v_checks;
m_u64 t964_968 = v_high;
m_u64 t970_971 = v_a;
m_u64 t973_974 = v_b;
m_u64 t976_977 = 0ULL;
m_u64 t979_980 = 0ULL;
m_u64 t958_981 = f_260_probe(t964_968,t970_971,t973_974,t976_977,t979_980);
v_checks = add(t948_955,t958_981,UINT64_MAX);
}
}
m_u64 t1000_1007 = v_checks;
m_u64 t1010_1016 = 196608ULL;
m_bool t1000_1016 = (m_int)t1000_1007==(m_int)t1010_1016;
check(t1000_1016);
m_u64 t1033_1039 = v_checks;
f_print_uint(t1033_1039);
m_slice t1056_1094 = LIT(" native byte order checks passed on ");
f_print_str(t1056_1094);
}
