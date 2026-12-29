// Keep the generated library and its optimizer flags identical to a
// normal shared-library build. The loader provides only the trial order.
extern int run_batches(const char *order);
int main(int argc, char **argv) {
    return argc == 2 ? run_batches(argv[1]) : 2;
}
