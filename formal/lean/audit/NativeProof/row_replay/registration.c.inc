        CHECK(fprintf(stderr, "I %zu %zu %zu %zu %zu %zu %zu %zu %d %zu %zu"
                      " %" PRIuPTR " %zu %zu %" PRIuPTR " %zu %zu\n",
                      row, event_count, ndrops, field_count, live, serial, insert, refused_at,
                      inside, incoming.key, incoming.value,
                      (uintptr_t)key.f0.ptr, (size_t)key.f0.len, (size_t)key.f0.cap,
                      (uintptr_t)value.ptr, (size_t)value.len, (size_t)value.cap) > 0);
        CHECK(live <= 2);
        for (size_t j = 0; j < live; ++j) {
            const Block *b = &blocks[j];
            CHECK(b->ptr == arena + j * SLOT_BYTES && b->size && b->size <= MAX_BYTES);
            CHECK(slot_size[j] == b->size && slot_owner[j] == b->id);
            CHECK(fprintf(stderr, "R %zu %zu %zu %" PRIuPTR " %zu %zu %d %zu %zu ",
                          row, event_count, j, (uintptr_t)b->ptr, b->size, b->id, b->claimed,
                          slot_owner[j], slot_size[j]) > 0);
            for (size_t k = 0; k < MAX_BYTES; ++k)
                CHECK(fprintf(stderr, "%02x", (unsigned)b->original[k]) == 2);
            CHECK(fputc(' ', stderr) != EOF);
            const unsigned char *p = b->ptr;
            for (size_t k = 0; k < b->size; ++k)
                CHECK(fprintf(stderr, "%02x", (unsigned)p[k]) == 2);
            CHECK(fputc('\n', stderr) != EOF);
        }
        for (size_t j = live; j < LIMIT; ++j) CHECK(!slot_owner[j] && !slot_size[j]);
