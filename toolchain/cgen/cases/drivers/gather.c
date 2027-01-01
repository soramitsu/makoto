int main(void) {
    const size_t depth = 65537;
    mk_s0 *tree = calloc(depth, sizeof(*tree));
    if (!tree) return 1;
    for (size_t j = 0; j < depth; ++j) {
        tree[j].f0 = (uint8_t)(j % 237);
        mk_s0 *child = j + 1 < depth ? tree + j + 1 : NULL;
        if (j & 1) tree[j].f1 = child;
        else tree[j].f2 = child;
    }
    __typeof__(GATHER(tree)) rows = GATHER(tree);
    int ok = rows.len == depth;
    for (size_t j = 0; j < rows.len; ++j) {
        uint8_t x = tree[depth - j - 1].f0;
        ok &= rows.ptr[j].data[0] == x && rows.ptr[j].data[1] == 255 - x;
    }
    free(rows.ptr);
    free(tree);
    return !ok;
}
