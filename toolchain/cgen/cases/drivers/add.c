/* The sum in twice the width is the model. For 128 bits it is the sign rule. */
#define CHECKED(name, word, call) \
static void name(word a, word b, uint32_t ok, word expected) { \
    word out = 42; \
    if (call(a, b, &out) != ok || out != (ok ? expected : (word)42)) abort(); \
} \
static void name##_limits(void) { \
    word min = (word)((word)1 << (sizeof(word) * 8 - 1)), max = (word)(min - 1); \
    word some[] = {min, (word)(min + 1), (word)-1, 0, 1, (word)(max - 1), max}; \
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) { \
        word a = some[i], b = some[j], sum = (word)(a + b); \
        name(a, b, !((a & min) == (b & min) && (sum & min) != (a & min)), sum); \
    } \
}
CHECKED(add_i8, uint8_t, ADD_I8)
CHECKED(add_i16, uint16_t, ADD_I16)
CHECKED(add_i32, uint32_t, ADD_I32)
CHECKED(add_i64, uint64_t, ADD_I64)
CHECKED(add_i128, mk_u128, ADD_I128)
int main(void) {
    add_i8_limits();
    add_i16_limits();
    add_i32_limits();
    add_i64_limits();
    add_i128_limits();
    for (int a = -128; a <= 127; a++) for (int b = -128; b <= 127; b++)
        add_i8((uint8_t)a, (uint8_t)b, a + b >= -128 && a + b <= 127, (uint8_t)(a + b));
    return 0;
}
