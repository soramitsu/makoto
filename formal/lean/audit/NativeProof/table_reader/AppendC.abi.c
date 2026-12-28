
_Static_assert(sizeof(mk_s6) == 48 && _Alignof(mk_s6) == 8 &&
               offsetof(mk_s6, f0) == 0 && offsetof(mk_s6, f1) == 24, "append entry layout");
_Static_assert(sizeof(mk_s5) == 24 && _Alignof(uint8_t) == 1, "append control layouts");
