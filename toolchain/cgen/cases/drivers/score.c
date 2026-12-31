/* A tree 100,001 deep would overflow the stack of a plain recursion. */
int main(void) {
    const size_t depth = 100001;
    mk_s0 *tree = calloc(2 * depth, sizeof(*tree));
    if (!tree) return 1;
    uint32_t expected = 0;
    for (size_t j = depth; j-- > 0;) {
        mk_s0 *leaf = tree + depth + j;
        leaf->f0 = (uint8_t)(j % 53);
        tree[j].f0 = (uint8_t)(j % 101);
        mk_s0 *child = j + 1 == depth ? NULL : tree + j + 1;
        tree[j].f1 = (j & 1) ? leaf : child;
        tree[j].f2 = (j & 1) ? child : leaf;
        uint32_t s = leaf->f0 + 1;
        expected = (tree[j].f0 + 1 + ((j & 1) ? 3*s + 5*expected : 3*expected + 5*s)) % 251;
    }
    int ok = SCORE(tree, UINT64_MAX) == expected
        && SCORE(tree, 0) == 17 && SCORE(tree, 1) == (1 + 8*17);
    free(tree);
    return !ok;
}
