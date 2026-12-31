int main(void) {
    uint32_t a[] = {2,3,4}, b[] = {5,7,11};
    mk_slice_uint32_t x = {a,3}, y = {b,3};
    return CALL(&x, &y, 0) != 0 || CALL(&x, &y, 1) != 10 || CALL(&x, &y, 4) != 116;
}
