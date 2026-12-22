/* Boot the complete generated C machine from reset. This translation unit
 * writes only RAM. The register declarations come from the selected model. */
#include "sail.h"
#include "rts.h"
#include "thumb_abi.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static void store(uint64_t pa, uint32_t bits, unsigned n) {
    for (unsigned i = 0; i < n; ++i)
        write_mem(pa + i, (bits >> (8 * i)) & 255);
}

static void observe(void) {
    const struct zProcState p = zPSTATE;
    const uint64_t row[] = {
        z_PC, zR0, zR1, z__ThisInstrEnc, z__ThisInstr, z__currentCond,
        z__BranchTaken, zBranchtypetaken, have_exception,
        zELR_EL1, zELR_EL3, zSPSR_EL1.zbits, zSPSR_EL3.zbits,
        zESR_EL1.zbits, zESR_EL2.zbits, zESR_EL3.zbits,
        zFAR_EL1, zFAR_EL2, zFAR_EL3, zSCR_EL3.zbits, zHCR_EL2.zbits,
        zSCTLR_EL1.zbits, zVBAR_EL1,
        p.zA, p.zALLINT, p.zBTYPE, p.zD, p.zDIT, p.zE, p.zEL, p.zEXLOCK,
        p.zF, p.zGE, p.zI, p.zIL, p.zIT, p.zJ, p.zM, p.zN, p.zPAN, p.zPM,
        p.zPPEND, p.zQ, p.zSM, p.zSP, p.zSS, p.zSSBS, p.zT, p.zTCO, p.zUAO,
        p.zV, p.zZ, p.zZA, p.znRW
    };
    for (unsigned i = 0; i < sizeof(row) / sizeof(*row); ++i)
        printf("%" PRIu64 " ", row[i]);
    gmp_printf("%Zd\n", zSEE);
}

int main(int argc, char **argv) {
    if (argc != 5)
        return 1;
    const unsigned limit = (unsigned)strtoul(argv[1], NULL, 10);
    const unsigned thumb = (unsigned)strtoul(argv[2], NULL, 10);
    const uint32_t first = (uint32_t)strtoul(argv[3], NULL, 10);
    const uint32_t second = (uint32_t)strtoul(argv[4], NULL, 10);
    if (!limit || limit > 4 || thumb > 1 || first > 65535 || second > 65535)
        return 2;
    const uint32_t boot[] = {
        0xd280a021, 0xd51e1101, 0xd5033fdf,  /* MOV X1,#0x501 / MSR SCR_EL3,X1 / ISB */
        0xd2b00001, 0xd51c1101, 0xd5033fdf,  /* MOV X1,#1<<31 / MSR HCR_EL2,X1 / ISB */
        thumb ? 0xd2803e01 : 0xd2803a01,     /* MOV X1,#0x1f0 or #0x1d0 */
        0xd51e4001,                           /* MSR SPSR_EL3,X1 */
        0xd2820001, 0xd51e4021, 0xd69f03e0   /* MOV X1,#4096 / MSR ELR_EL3,X1 / ERET */
    };
    const uint16_t instructions[] = { first, second, 0x2022, 0x2033, 0x2044, 0x2055, 0x2066 };
    model_init();
    z__InitSystem(UNIT);
    observe();
    for (unsigned i = 0; i < sizeof(boot) / sizeof(*boot); ++i)
        store(4 * i, boot[i], 4);
    store(0x600, 0xd69f03e0, 4); /* ERET at the lower-AArch32 synchronous vector */
    for (unsigned i = 0; i < sizeof(instructions) / sizeof(*instructions); ++i)
        store(4096 + 2 * i, instructions[i], 2);
    for (unsigned i = 0; i < sizeof(boot) / sizeof(*boot) + limit; ++i) {
        if (have_exception)
            return 3;
        zstep_model(UNIT);
        observe();
    }
    if (have_exception)
        return 4;
    model_fini();
    return 0;
}
