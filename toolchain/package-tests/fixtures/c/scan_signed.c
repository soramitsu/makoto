int main(int argc, char **argv) {
    (void)argv;
    uint8_t data[257];
    memset(data, 0x79, sizeof data);
    mk_slice_uint8_t v = {data, sizeof data};
    for (size_t hit = 0; hit <= sizeof data; ++hit) {
        if (hit < sizeof data) data[hit] = 0xf9;
        uint64_t expected = hit + (hit < sizeof data);
        if (FIND(&v,0,sizeof data,0xf9) != hit || LINE(&v,0) != expected) return 1;
        if (hit < sizeof data) data[hit] = 0x79;
    }
    data[1] = 0xf9;
    v.len = 2;
    if (FIND(&v,0,80,0xf9) != 1) return 2;
    if (argc > 1) return FIND(&v,2,80,0xf9) != 3;
    return 0;
}
