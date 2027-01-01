int main(int argc, char **argv) {
    uint8_t first[] = {1, 2}, second[] = {6, 7};
    mk_slice_uint8_t a = {first, 2}, b = {second, 2};
    if (argc < 2) return 10;
    switch (argv[1][0]) {
    case 'a': {
        first[0] = 254;
        if (BATCH(&a, 0, 1) != 0 || BATCH(&a, 8, 0) != 0 || scans != 0) return 11;
        first[0] = 0;
        if (BATCH(&a, 1, 1) != 1 || scans != 1) return 12;
        if (BATCH(&a, 8, 1) != 8 || scans != 2) return 13;
        first[0] = 255;
        if (BATCH(&a, 8, 1) != 0 || scans != 3) return 14;
        uint8_t *allocation = malloc(2);
        if (!allocation) return 15;
        memcpy(allocation, second, 2);
        a.data = allocation;
        if (BATCH(&a, 8, 1) != 8 || scans != 4) return 16;
        free(allocation);
        return 0;
    }
    case 'k':
        first[0] = 255;
        if (KEYS(&a, &b, 0, 5) != 30 || scans != 8) return 21;
        if (KEYS(&a, &b, 1, 3) != 42 || scans != 14) return 22;
        return 0;
    case 'w':
        return WRITE_BETWEEN(&a) != 2 || first[0] != 255 || scans != 2;
    case 'e':
        a.len = 1;
        return EFFECTS(&a, 3) != 6 || first[0] != 4 || observations != 3 || changes != 3;
    case 'i':
        a.len = 1;
        return READ_EFFECTS(&a, 3) != 3 || observations != 3;
    case 'l':
        return package_main() != 0 || scans != 1 || REINITIALIZED(4) != 3 || scans != 5;
    case 'd':
        first[1] = 254;
        DIRECT(&a, 0, a.len);
        return 31;
    case 'f':
        first[1] = 254;
        BATCH(&a, 8, 1);
        return 32;
    case 'p':
        first[0] = 254;
        BEFORE(&a, 0);
        return 33;
    default: return 34;
    }
}
