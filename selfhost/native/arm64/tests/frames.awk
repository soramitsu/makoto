# Write functions with frames around the size of a page and around the reach
# of a load. Each fills as many registers as sizes says and folds them in
# an order that mixes near and far slots. A nested call checks that frames
# are apart. The values depend on the depth, so that none is a constant,
# which would need no home.
BEGIN {
    n = split(sizes, size, " ")
    print "flow 2"
    for (i = 1; i <= n; i++) {
        # Registers 0 to 3 are the depth, the total, a constant and a bool.
        r = size[i] + 4
        printf "func %d fill_%d 1 u64\nregs u64 u64 u64 bool", i - 1, size[i]
        for (k = 4; k < r; k++) printf " u64"
        print "\nslots -\nblock 0\nat 1"
        for (k = 4; k < r; k++) printf "const 2 %d\naddw %d 2 0\n", (k - 4) * (k - 4) + 1, k
        printf "const 1 0\nconst 2 0\ngt 3 0 2\nbranch 3 1 2\nblock 1\nat 2\nconst 2 1\nsub 2 0 2\ncall 1 %d 2\njump 2\nblock 2\nconst 2 31\n", i - 1
        for (k = 0; k < size[i]; k++) {
            at = k % 2 ? r - (k + 1) / 2 : 4 + k / 2
            printf "mulw 1 1 2\naddw 1 1 %d\n", at
        }
        print "addw 1 1 0\nret 1\nendfunc"
    }
    printf "func %d main 0 void\nregs u64 u64\nslots -\nblock 0\n", n
    for (i = 1; i <= n; i++) printf "const 0 2\ncall 1 %d 0\nrt - print_uint 1\nrt - println\n", i - 1
    printf "ret -\nendfunc\nentry %d\nend\n", n
}
