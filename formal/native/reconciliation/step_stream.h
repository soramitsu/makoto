/* Passive per-instruction recording for the pinned one-boot adapter.
 * All channels are untrusted evidence. Full register state is sampled,
 * then encoded as a canonical sparse difference from the prior bank. */
static struct {
    FILE *file;
    uint64_t pc, before[WORDS], addresses[64];
    unsigned char fetch[4], values[64], events[255];
    unsigned fetched, used, data, writing;
    bool active;
} stream;

/* The observer is also a client of the indirect Z register array.
 * Validate before the boot import and every subsequent sample. */
static mpz_ptr step_vector(size_t r) {
    require_ok(z_Z.len == 32, "unexpected vector count");
    size_t i = sail_heap_index(z_Z.data, z_Z.len, sizeof(*z_Z.data), r);
    mpz_ptr z = sail_heap_bits(z_Z.data[i].bits, 0);
    require_ok(z_Z.data[i].len >= 128 && mpz_sgn(z) >= 0, "invalid vector value");
    return z;
}

static void step_bank(uint64_t *bank) {
    for (unsigned r=0; r<31; ++r) bank[r] = *gprs[r];
    bank[SP] = zSP_EL0;
    bank[NZCV] = zPSTATE.zN<<31 | zPSTATE.zZ<<30 | zPSTATE.zC<<29 | zPSTATE.zV<<28;
    for (unsigned r=0; r<32; ++r) {
        mpz_srcptr z = step_vector(r);
        bank[V+2*r] = mpz_getlimbn(z, 0);
        bank[V+2*r+1] = mpz_getlimbn(z, 1);
    }
}

static void step_open(void) {
    _Static_assert(WORDS == 97, "register layout");
    stream.file = fopen("instructions.bin", "wbx");
    require_ok(stream.file != NULL, "step file");
    step_bank(stream.before);
}

static void step_start(void) {
    stream.pc = z_PC;
    stream.fetched = stream.used = stream.data = stream.writing = 0;
    stream.active = true;
}

/* Each observed physical byte has one event tag. Table bytes use the
 * offset in the root table. Fetch bytes use their offset in the word.
 * Data bytes use 128 + ordinal. Keep repeats, direction, address and
 * value, including writes of the original value. */
uint64_t step_byte(uint64_t addr, uint64_t value, bool writing) {
    if (!stream.active) return value;
    require_ok(value < 256 && stream.used < sizeof stream.events, "step event bounds");
    unsigned tag;
    if (addr-table < 4096) {
        uint64_t offset = addr-table;
        uint64_t i = offset/8;
        uint64_t desc = (i << 30) | 0x741 | (1ULL<<53) | (i==4 ? 0x80 : 1ULL<<54);
        require_ok(!writing && i>=4 && i<16 && value==((desc >> (8*(offset%8)))&255),
                   "wrong descriptor byte");
        tag = (unsigned)offset;
    } else if (addr-stream.pc < 4) {
        tag = (unsigned)(addr-stream.pc);
        require_ok(!writing && !(stream.fetched & (1u<<tag)), "repeated instruction byte");
        stream.fetch[tag] = value;
        stream.fetched |= 1u<<tag;
    } else {
        require_ok(stream.data<64 && (!stream.data || stream.writing==writing),
                   "unexpected mixed or long data transfer");
        tag = 128+stream.data;
        stream.writing = writing;
        stream.addresses[stream.data] = addr;
        stream.values[stream.data++] = value;
    }
    stream.events[stream.used++] = tag;
    return value;
}

static void step_save(void) {
    stream.active = false;
    require_ok(stream.fetched==15, "missing instruction fetch");
    uint64_t now[WORDS];
    unsigned char packet[16+255+9*(64+WORDS)];
    step_bank(now);
    memcpy(packet, &z_PC, 8);
    memcpy(packet+8, stream.fetch, 4);
    packet[12] = stream.used;
    packet[13] = stream.data;
    packet[14] = stream.writing;
    packet[15] = 0;
    size_t pos = 16;
    memcpy(packet+pos, stream.events, stream.used);
    pos += stream.used;
    for (unsigned j=0; j<stream.data; ++j) {
        memcpy(packet+pos, &stream.addresses[j], 8);
        pos += 8;
        packet[pos++] = stream.values[j];
    }
    for (unsigned j=0; j<WORDS; ++j) {
        if (stream.before[j] == now[j]) continue;
        ++packet[15];
        packet[pos++] = j;
        memcpy(packet+pos, &now[j], 8);
        pos += 8;
        stream.before[j] = now[j];
    }
    require_ok(fwrite(packet, 1, pos, stream.file)==pos, "step write");
}

static void step_close(void) {
    require_ok(!fclose(stream.file), "step close");
}
