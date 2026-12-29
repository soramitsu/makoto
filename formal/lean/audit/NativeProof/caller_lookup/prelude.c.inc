        size_t slot = 0;
        for (size_t i = 0; i < key.f0.len; ++i) slot = (3 * slot + key.f0.ptr[i]) % 4;
        Chain *c = &owners[slot];
        const mk_vec_mk_s6 before = table.f0.data[slot];
        CHECK(before.len == c->len && before.cap == c->cap);
        size_t at = 0;
        while (at < c->len) {
            mk_vec_uint8_t k = before.ptr[at].f0.f0;
            if (k.len == key.f0.len && (!k.len || !memcmp(k.ptr, key.f0.ptr, k.len))) break;
            ++at;
        }
        int hit = at < c->len;
        int grows = insert && !hit && c->len == c->cap;
        size_t next_cap = grows ? (c->cap ? 2 * c->cap : 1) : c->cap;
        CHECK(next_cap <= MAX_CHAIN);
