/* Values that are equal in Core may differ in their padding and in the payload
 * of an empty option. An array comparison must see every element. */
#define ARRAY(FUNCTION, TYPE, MEMBER, LEN) do { \
    struct { unsigned char prefix; TYPE arr; } x = {0}, y = {0}; \
    for (size_t i = 0; i < LEN; ++i) x.arr.data[i]MEMBER = y.arr.data[i]MEMBER = i & 1; \
    if (!FUNCTION(&x.arr, &y.arr)) return 1; \
    for (size_t i = 0; i < LEN; ++i) { \
        y.arr.data[i]MEMBER ^= 1; \
        if (FUNCTION(&x.arr, &y.arr)) return 2; \
        y.arr.data[i]MEMBER ^= 1; \
    } } while (0)
int main(void) {
    mk_s0 left = {.f0 = 9, .f1 = 42}, right = {.f0 = 9, .f1 = 42};
    enum { word_offset = offsetof(mk_s0, f1) };
    _Static_assert(word_offset > sizeof(left.f0), "the record needs padding");
    memset((unsigned char *)&left + sizeof(left.f0), 0x22, word_offset - sizeof(left.f0));
    memset((unsigned char *)&right + sizeof(left.f0), 0x99, word_offset - sizeof(left.f0));
    if (!memcmp(&left, &right, sizeof(left))) return 3;
    if (!SAME(&left, &right)) return 4;
    right.f1 = 43;
    if (SAME(&left, &right)) return 5;
    mk_opt_uint64_t a = {.tag = 0, .value = 11}, b = {.tag = 0, .value = 12};
    if (!OPTION(&a, &b)) return 6;
    a.tag = 1;
    if (OPTION(&a, &b)) return 7;
    b.tag = 1;
    if (OPTION(&a, &b)) return 8;
    b.value = 11;
    if (!OPTION(&a, &b)) return 9;
    ARRAY(ARRAY_0, mk_a17_uint8_t, , 17);
    ARRAY(ARRAY_1, mk_a15_uint8_t, , 15);
    ARRAY(ARRAY_2, mk_a16_uint8_t, , 16);
    ARRAY(ARRAY_3, mk_a19_uint16_t, , 19);
    ARRAY(ARRAY_4, mk_a9_uint32_t, , 9);
    ARRAY(ARRAY_5, mk_a4_uint64_t, , 4);
    ARRAY(ARRAY_6, mk_a5_uint64_t, , 5);
    ARRAY(ARRAY_7, mk_a3_mk_e1, .tag, 3);
    ARRAY(ARRAY_8, mk_a4_mk_e1, .tag, 4);
    ARRAY(ARRAY_9, mk_a17_mk_e1, .tag, 17);
    return 0;
}
