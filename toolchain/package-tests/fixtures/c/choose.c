/* Call the function `failing` with the number of a case. */
#include <stdlib.h>
int main(int argc, char **argv) {
    fn_failing((uint8_t)(argc > 1 ? atoi(argv[1]) : 0));
    return 0;
}
