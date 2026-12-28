
_Static_assert(sizeof(mk_vec_mk_s6) == 24 && offsetof(mk_vec_mk_s6, ptr) == 0 &&
               offsetof(mk_vec_mk_s6, len) == 8 && offsetof(mk_vec_mk_s6, cap) == 16, "bucket fields");
_Static_assert(sizeof(mk_s4) == 96 && offsetof(mk_s4, f0) == 0 &&
               offsetof(mk_a4_mk_vec_mk_s6, data) == 0, "table fields");
_Static_assert(sizeof(mk_s2) == 104 && offsetof(mk_s2, f0) == 0 &&
               offsetof(mk_s2, f1) == 96 && sizeof(mk_box_mk_s0) == 8, "store fields");
