/* Maintainer adapter for the pinned Arm Sail C snapshot and its matching
 * runtime. The model implements fetch, translation, decode, execute and PC
 * advance. This file only seeds a private machine and observes its state. */
#include "sail.h"
#include "rts.h"
#include "arm_snapshot.h"

extern unit zTTBR0_EL1_write(struct zTTBR0_EL1_Type);

static void require_ok(bool ok, const char *error) {
    if (!ok) {
        fprintf(stderr, "Sail: %s\n", error);
        exit(1);
    }
}

static void receive(void *p, size_t n) {
    require_ok(fread(p, 1, n, stdin) == n, "short command");
}

static void send_bytes(const void *p, size_t n) {
    require_ok(fwrite(p, 1, n, stdout) == n, "short response");
}

static const uint64_t table = 0x40000000;
static const uint64_t start = 1ULL << 32, end = 1ULL << 34;

#ifdef MAKOTO_SAIL_TRACE
#include "vector_trace.h"
#endif

/* Non-secure EL0, masked interrupts, AArch64 and AdvSIMD. A single
 * 4 KiB level-one translation table, 39-bit VAs and 40-bit PAs. Only
 * 4..16 GiB is mapped. The first GiB is read-only code. Remaining
 * blocks are writable and execute-never. The table itself is unmapped. */
static void boot(void) {
    model_init();
    z__InitSystem(UNIT);
    require_ok(!have_exception && z_Z.len == 32, "bad reset");
    require_ok((zID_AA64MMFR0_EL1.zbits & 15) >= 2, "short physical addresses");
    zSCR_EL3.zbits = 0x501;
    zHCR_EL2.zbits = 1ULL << 31;
    zCPTR_EL3.zbits = 0;
    zCPTR_EL2.zbits = 0x33ff;
    zCPACR_EL1.zbits = 3 << 20;
    zMAIR_EL1.zbits = 0xff;
    zTCR_EL1.zbits = 0x0280993519ULL;
    /* The low half aliases the non-secure TTBR0 bank in this model. */
    struct zTTBR0_EL1_Type root;
    CREATE(lbits)(&root.zbits);
    root.zbits.len = 128;
    mpz_set_ui(*root.zbits.bits, table);
    zTTBR0_EL1_write(root);
    KILL(lbits)(&root.zbits);
    zSCTLR_EL1.zbits = 0x30d00805;
    for (uint64_t i = 4; i < 16; ++i) {
        uint64_t desc = (i << 30) | 0x741 | (1ULL << 53);
        desc |= i == 4 ? 0x80 : 1ULL << 54;
        for (size_t b = 0; b < 8; ++b)
            write_mem(table + 8*i + b, (desc >> (8*b)) & 255);
    }
    zPSTATE = (struct zProcState){ .zD=1, .zA=1, .zI=1, .zF=1 };
}

/* Native-endian uint64_t stream on little-endian ARM64. */
enum { SP = 31, NZCV, V, WORDS = V + 64 };
#ifdef MAKOTO_SAIL_CONTINUOUS
#include "vector_continuous.h"
#else
static void run(uint64_t pc) {
    uint64_t hdr[4], regs[WORDS];
    receive(hdr, sizeof(hdr));
    uint64_t stop=hdr[0], limit=hdr[1], inputs=hdr[2], outputs=hdr[3];
    require_ok(limit && limit <= 50000000 && inputs <= 128 && outputs <= 128,
               "invalid execution bounds");
    receive(regs, sizeof(regs));
    z_PC = pc;
    for (size_t r=0; r<31; r++) *gprs[r] = regs[r];
    zSP_EL0 = regs[SP];
    zPSTATE.zN = (regs[NZCV] >> 31) & 1;
    zPSTATE.zZ = (regs[NZCV] >> 30) & 1;
    zPSTATE.zC = (regs[NZCV] >> 29) & 1;
    zPSTATE.zV = (regs[NZCV] >> 28) & 1;
    for (size_t r=0; r<32; r++)
        mpz_import(*z_Z.data[r].bits, 2, -1, 8, 0, 0, regs+V+2*r);
    uint64_t spans[256][2];
    receive(spans, (inputs+outputs)*sizeof(spans[0]));
    unsigned char bytes[65536];
    for (size_t i=0; i<inputs+outputs; i++) {
        uint64_t a=spans[i][0], n=spans[i][1];
        require_ok(start<=a && a<=end && n<=end-a && n<=0x100000, "invalid span");
        if (i>=inputs) continue;
        while (n) {
            size_t len = n<sizeof(bytes) ? n : sizeof(bytes);
            receive(bytes, len);
            for (size_t j=0; j<len; j++) write_mem(a++, bytes[j]);
            n -= len;
        }
    }
    uint64_t steps=0;
#ifdef MAKOTO_SAIL_TRACE
    trace_begin(spans, inputs, stop);
#endif
    while (steps<limit && z_PC!=stop) {
        uint64_t at = z_PC;
        require_ok(at>=start && at<start+(1ULL<<30) && !(at & 3), "bad fetch");
#ifdef MAKOTO_SAIL_TRACE
        trace_instruction(at);
#endif
        zstep_model(UNIT);
        steps++;
        if (have_exception || zPSTATE.zEL || zPSTATE.znRW) {
            fprintf(stderr, "Sail trap at %#llx, step %llu, PC %#llx, EL %llu, "
                    "ESR %#llx/%#llx/%#llx FAR %#llx/%#llx/%#llx\n",
                    at, steps, z_PC, zPSTATE.zEL,
                    zESR_EL1.zbits, zESR_EL2.zbits, zESR_EL3.zbits,
                    zFAR_EL1, zFAR_EL2, zFAR_EL3);
            exit(1);
        }
    }
#ifdef MAKOTO_SAIL_TRACE
    trace_finish();
#endif
    for (size_t r=0; r<31; r++) regs[r] = *gprs[r];
    regs[SP] = zSP_EL0;
    regs[NZCV] = zPSTATE.zN<<31 | zPSTATE.zZ<<30 | zPSTATE.zC<<29 | zPSTATE.zV<<28;
    for (size_t r=0; r<32; r++) {
        regs[V+2*r] = mpz_getlimbn(*z_Z.data[r].bits, 0);
        regs[V+2*r+1] = mpz_getlimbn(*z_Z.data[r].bits, 1);
    }
    uint64_t answer[] = {0x5341494c, steps, z_PC};
    send_bytes(answer, sizeof(answer));
    send_bytes(regs, sizeof(regs));
    for (size_t i=inputs; i<inputs+outputs; i++) {
        uint64_t a=spans[i][0], n=spans[i][1];
        while (n) {
            size_t len = n<sizeof(bytes) ? n : sizeof(bytes);
            for (size_t j=0; j<len; j++) bytes[j] = read_mem(a++);
            send_bytes(bytes, len);
            n -= len;
        }
    }
    require_ok(!fflush(stdout), "flush");
}

int main(void) {
    _Static_assert(GMP_NUMB_BITS == 64, "64-bit GMP required");
    boot();
    for (;;) {
        uint64_t pc;
        receive(&pc, sizeof(pc));
        if (!pc) break;
        run(pc);
    }
    model_fini();
    return 0;
}
#endif
