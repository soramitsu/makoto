static uint8_t (*const probes[])(void) = { PROBES };
int main(int argc, char **argv) {
    return argc == 2 ? probes[atoi(argv[1])]() : 1;
}
