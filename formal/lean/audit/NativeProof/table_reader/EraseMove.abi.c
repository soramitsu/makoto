
_Static_assert(sizeof(size_t) == 8 && sizeof(uint64_t) == 8, "erase widths");
_Static_assert(sizeof(mk_s5) == 24 && sizeof(mk_vec_uint8_t) == 24, "entry fields");
_Static_assert(sizeof(mk_s6) == 48 && _Alignof(mk_s6) == 8 &&
               offsetof(mk_s6, f0) == 0 && offsetof(mk_s6, f1) == 24, "erase stride");
