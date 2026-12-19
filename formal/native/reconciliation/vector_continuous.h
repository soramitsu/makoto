/* One boot, one complete memory image, one step loop. Boundary handling
 * changes only host observation buffers. No predicted states are inputs. */
#include <string.h>

extern struct zFPCR_Type {uint64_t zbits;} zFPCR;
extern struct zFPSR_Type {uint64_t zbits;} zFPSR;
unsigned trace_index;
static const uint64_t entry_pc = 0x1001b89d0ULL, resume_pc = 0x100184aacULL;
static const uint64_t return_pc = 0x340000000ULL;
static uint64_t full[13][2], window[13][2], target;
static unsigned char *initial[13];

/* Count deviations from the initial control state, excluding the four
 * flags in the visible bank. Observe every step, even inside a batch. */
enum { CONTROLS = 44 };
static uint64_t baseline[CONTROLS], deviations[CONTROLS], samples;
static void observe_controls(void) {
    const struct zProcState p = zPSTATE;
    uint64_t now[] = {
        p.zA, p.zALLINT, p.zBTYPE, p.zD, p.zDIT, p.zE, p.zEL, p.zEXLOCK,
        p.zF, p.zGE, p.zI, p.zIL, p.zIT, p.zJ, p.zM, p.zPAN, p.zPM, p.zPPEND,
        p.zQ, p.zSM, p.zSP, p.zSS, p.zSSBS, p.zT, p.zTCO, p.zUAO, p.zZA, p.znRW,
        zSCR_EL3.zbits, zHCR_EL2.zbits, zCPTR_EL3.zbits, zCPTR_EL2.zbits,
        zCPACR_EL1.zbits, zMAIR_EL1.zbits, zTCR_EL1.zbits, zSCTLR_EL1.zbits,
        zID_AA64MMFR0_EL1.zbits, zFPCR.zbits, zFPSR.zbits, z_TTBR0_EL1.zbits.len,
        mpz_getlimbn(*z_TTBR0_EL1.zbits.bits, 0), mpz_getlimbn(*z_TTBR0_EL1.zbits.bits, 1),
        z_Z.len, have_exception
    };
    _Static_assert(sizeof(now) == sizeof(baseline), "control layout");
    if (!samples) memcpy(baseline, now, sizeof(now));
    for (size_t i=0; i<CONTROLS; i++) deviations[i] += now[i] != baseline[i];
    ++samples;
}

static void begin_observation(void) {
    require_ok(trace_index <= 32, "too many calls");
    target = trace_index == 32 ? return_pc : trace_index%2 ? resume_pc : entry_pc;
    memcpy(window, full, sizeof(full));
    if (trace_index%2) {
        size_t lo = (trace_index/2)*65535, rows = trace_index == 31 ? 16975 : 65535;
        for (size_t j=5; j<13; ++j) {
            size_t stride = j == 5 || j == 12 ? 1 : 8;
            window[j][0] += lo*stride;
            window[j][1] = rows*stride;
        }
    }
    memset(accesses, 0, sizeof(accesses));
    trace_begin(window, trace_index%2 ? 13 : 5, target);
}

static void snapshot(FILE *out, uint64_t steps, uint64_t spans[][2], size_t n) {
    uint64_t regs[WORDS], hdr[] = {0x5341494c, steps, z_PC};
    for (size_t r=0; r<31; r++) regs[r] = *gprs[r];
    regs[SP] = zSP_EL0;
    regs[NZCV] = zPSTATE.zN<<31 | zPSTATE.zZ<<30 | zPSTATE.zC<<29 | zPSTATE.zV<<28;
    for (size_t r=0; r<32; r++) {
        regs[V+2*r] = mpz_getlimbn(*z_Z.data[r].bits, 0);
        regs[V+2*r+1] = mpz_getlimbn(*z_Z.data[r].bits, 1);
    }
    require_ok(out && fwrite(hdr, 1, sizeof(hdr), out) == sizeof(hdr) &&
               fwrite(regs, 1, sizeof(regs), out) == sizeof(regs), "state dump");
    unsigned char block[65536];
    for (size_t j=0; j<n; ++j) {
        for (size_t k=0; k<spans[j][1];) {
            size_t len = spans[j][1]-k;
            if (len > sizeof(block)) len = sizeof(block);
            for (size_t i=0; i<len; i++) block[i] = read_mem(spans[j][0]+k+i);
            require_ok(fwrite(block, 1, len, out) == len, "memory dump");
            k += len;
        }
    }
    require_ok(!fclose(out), "state close");
}

static void initialize(void) {
    uint64_t hdr[5], regs[WORDS];
    receive(hdr, sizeof(hdr));
    require_ok(hdr[0] == 0x100177628ULL && hdr[1] == return_pc &&
               hdr[2] == 20069979 && hdr[3] == 13 && !hdr[4], "wrong retail request");
    receive(regs, sizeof(regs));
    require_ok(!(regs[NZCV] & ~0xf0000000ULL), "bad flags");
    z_PC = hdr[0];
    for (size_t r=0; r<31; r++) *gprs[r] = regs[r];
    zSP_EL0 = regs[SP];
    zPSTATE.zN = (regs[NZCV] >> 31) & 1;
    zPSTATE.zZ = (regs[NZCV] >> 30) & 1;
    zPSTATE.zC = (regs[NZCV] >> 29) & 1;
    zPSTATE.zV = (regs[NZCV] >> 28) & 1;
    for (size_t r=0; r<32; r++)
        mpz_import(*z_Z.data[r].bits, 2, -1, 8, 0, 0, regs+V+2*r);
    receive(full, sizeof(full));
    for (size_t j=0; j<13; j++) {
        uint64_t a=full[j][0], n=full[j][1];
        require_ok(start<=a && a<end && n && n<=end-a && n<=8000000, "invalid span");
        if (j>=5) require_ok(n == (j==5 || j==12 ? 1000000 : 8000000), "column width");
        for (size_t k=0; k<j; k++)
            require_ok(full[k][0]+full[k][1]<=a || a+n<=full[k][0], "overlap");
        initial[j] = malloc(n);
        require_ok(initial[j] != NULL, "input allocation");
        receive(initial[j], n);
        for (size_t k=0; k<n; ++k) write_mem(a+k, initial[j][k]);
    }
    require_ok(fgetc(stdin)==EOF && !ferror(stdin), "extra input");
}

int main(void) {
    _Static_assert(GMP_NUMB_BITS == 64, "64-bit GMP required");
    boot();
    initialize();
    observe_controls();
    snapshot(fopen("opening.bin","wbx"), 0, full, 13);
    begin_observation();
    uint64_t steps = 0, previous = 0;
    while (z_PC != return_pc) {
        require_ok(steps < 20069979 && z_PC>=start && z_PC<start+(1ULL<<30) &&
                   !(z_PC & 3), "execution bounds");
        trace_instruction(z_PC);
        zstep_model(UNIT);
        steps++;
        require_ok(!have_exception && !zPSTATE.zEL && !zPSTATE.znRW, "Sail trap");
        observe_controls();
        if (z_PC == target) {
            trace_finish();
            snapshot(open_trace("out"), steps-previous, window, count);
            previous = steps;
            fprintf(stderr, "%u %llu %#llx\n", trace_index, steps, z_PC);
            ++trace_index;
            if (z_PC != return_pc) begin_observation();
        }
    }
    require_ok(trace_index == 33 && steps == 20069979 && previous == steps, "early return");
    for (size_t j=0; j<13; ++j) {
        if (j>=2) for (size_t k=0; k<full[j][1]; k++)
            require_ok(read_mem(full[j][0]+k)==initial[j][k], "input changed");
        free(initial[j]);
    }
    send_bytes(&samples, sizeof(samples));
    send_bytes(baseline, sizeof(baseline));
    send_bytes(deviations, sizeof(deviations));
    model_fini();
    return 0;
}
