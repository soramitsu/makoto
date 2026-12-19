#include <arm_neon.h>
typedef __uint128_t total128;
typedef struct { uint64x2_t low, carry; } sums2;

static inline void accumulate2(sums2 *s, uint64x2_t x) {
    uint64x2_t next = vaddq_u64(s->low, x);
    s->carry = vsubq_u64(s->carry, vcltq_u64(next, x));
    s->low = next;
}

static inline total128 combine2(sums2 s) {
    return ((total128)vaddvq_u64(s.carry) << 64)
         + (total128)vgetq_lane_u64(s.low, 0) + vgetq_lane_u64(s.low, 1);
}

static inline int merge_wide(mk_s0 *x, total128 delta) {
    total128 old = ((total128)x->f0 << 64) | x->f1;
    total128 next = old + delta;
    x->f0 = next >> 64;
    x->f1 = (uint64_t)next;
    return next >= old;
}

static mk_s3 vector_batch(mk_s1 *out, const mk_slice_uint8_t *kind,
    const mk_slice_uint64_t *scheduled, const mk_slice_uint64_t *collected,
    const mk_slice_uint64_t *waived, const mk_slice_uint64_t *count,
    const mk_slice_uint64_t *assessed_count, const mk_slice_uint64_t *assessed_fee,
    const mk_slice_uint8_t *flags) {
    const uint64_t len = kind->len;
    if (len > 65535 || scheduled->len != len || collected->len != len ||
        waived->len != len || count->len != len || assessed_count->len != len ||
        assessed_fee->len != len || flags->len != len)
        return (mk_s3){0,7};
    mk_s1 acc = *out;
    uint64_t i = 0;
    enum { GROUP = 256 };
    for (; i+GROUP <= len; i += GROUP) {
        sums2 mc = {0}, mw = {0}, pc = {0}, total = {0};
        uint64x2_t bad = vdupq_n_u64(0);
        uint8x8_t bad_flags = vdup_n_u8(0);
        uint8x8_t payments = vdup_n_u8(0);
        for (uint64_t j = i; j < i+GROUP; j += 8) {
            uint8x8_t k = vld1_u8(kind->data+j);
            uint8x8_t f = vld1_u8(flags->data+j);
            payments = vadd_u8(payments, k);
            uint8x8_t pay = vceq_u8(k, vdup_n_u8(1));
            uint8x8_t mask = vbsl_u8(pay, vdup_n_u8(15), vdup_n_u8(7));
            uint8x8_t expected = vbsl_u8(pay, vdup_n_u8(11), vdup_n_u8(4));
            bad_flags = vorr_u8(bad_flags, veor_u8(vand_u8(f,mask), expected));
            uint16x8_t tags = vmovl_u8(k);
            uint32x4_t a = vmovl_u16(vget_low_u16(tags));
            uint32x4_t b = vmovl_high_u16(tags);
            uint64x2_t row[4] = {vmovl_u32(vget_low_u32(a)), vmovl_high_u32(a),
                                 vmovl_u32(vget_low_u32(b)), vmovl_high_u32(b)};
            #pragma clang loop unroll(full)
            for (int t = 0; t < 4; ++t) {
                uint64_t l = j + 2*t;
                uint64x2_t c = vld1q_u64(collected->data+l);
                uint64x2_t s = vld1q_u64(scheduled->data+l);
                uint64x2_t n = vld1q_u64(count->data+l);
                uint64x2_t w = vld1q_u64(waived->data+l);
                uint64x2_t ac = vld1q_u64(assessed_count->data+l);
                uint64x2_t af = vld1q_u64(assessed_fee->data+l);
                uint64x2_t p = vcgtq_u64(n,vdupq_n_u64(0));
                uint64x2_t mismatch = (ac ^ n) | (af ^ c) | w;
                bad |= ((s-c)^w) | vcgtq_u64(c,s) | (p & mismatch) | (row[t]+p);
                accumulate2(&total,n);
                accumulate2(&pc,c & p);
                accumulate2(&mc,vbicq_u64(c,p));
                accumulate2(&mw,w);
            }
        }
        if (vmaxv_u8(bad_flags) || vmaxvq_u8(vreinterpretq_u8_u64(bad))) break;
        uint64_t paid = vaddlv_u8(payments);
        mk_s1 next = acc;
        if (__builtin_add_overflow(acc.f0, GROUP-paid, &next.f0) ||
            __builtin_add_overflow(acc.f4, paid, &next.f4)) break;
        total128 received = combine2(mc), forgiven = combine2(mw);
        if (!merge_wide(&next.f1,received+forgiven) ||
            !merge_wide(&next.f2,received) || !merge_wide(&next.f3,forgiven) ||
            !merge_wide(&next.f5,combine2(total)) || !merge_wide(&next.f6,combine2(pc))) break;
        acc = next;
    }
    mk_s3 result = {len,0};
    if (i < len) {
        #define TAIL(t,col) &(mk_slice_##t){col->data+i,len-i}
        result = mk_fn7(&acc, TAIL(uint8_t,kind), TAIL(uint64_t,scheduled),
            TAIL(uint64_t,collected), TAIL(uint64_t,waived), TAIL(uint64_t,count),
            TAIL(uint64_t,assessed_count), TAIL(uint64_t,assessed_fee), TAIL(uint8_t,flags));
        #undef TAIL
        result.f0 += i;
    }
    *out = acc;
    return result;
}

