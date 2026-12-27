static void check(int result, int expected) {
    if (result != expected || calls != expected) exit(1);
    calls = 0;
}

int main(void) {
    uint64_t lanes[24] = {0};
    uint64_t *out = lanes + 8;
    const uint64_t *inputs[] = {lanes, out + 4};
    check(scalar(out, out, 4, NULL), 1);
    check(scalar(out, out + 4, 4, NULL), 1);
    check(scalar(out, out - 4, 4, NULL), 1);
    check(scalar(out, out + 1, 4, NULL), 0);
    check(scalar(out, out - 1, 4, NULL), 0);
    check(scalar(out, out, SIZE_MAX / 8 + 1, NULL), 0);
    check(paired(out, inputs, 4, NULL), 1);
    inputs[1] = out;
    check(paired(out, inputs, 4, NULL), 1);
    inputs[1] = out + 1;
    check(paired(out, inputs, 4, NULL), 0);
    inputs[1] = out - 1;
    check(paired(out, inputs, 4, NULL), 0);
    inputs[1] = lanes;
    inputs[0] = out + 1;
    check(paired(out, inputs, 4, NULL), 0);
    inputs[0] = out;
    check(paired(out, inputs, SIZE_MAX / 8 + 1, NULL), 0);
}
