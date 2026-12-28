#define _POSIX_C_SOURCE 200809L
#include "local_output_observe.c"
int main(void) {
    FILE *plain = fopen("plain.search", "w");
    FILE *transfer = fopen("transfer.log", "a");
    FILE *lookup = fopen("lookup.log", "w");
    int i = 0;
    printf("a%d", ++i);
    fprintf(plain, "b%d", ++i);
    if (i != 2) return 2;
    fputs("c\n", stderr);
    fwrite("x\0\n", 1, 3, transfer);
    putchar('\n');
    fputc('\n', plain);
    fputs("e\n", lookup);
    fclose(plain);
    fclose(transfer);
    fclose(lookup);
    lookup = fopen("lookup.log", "a");
    fputs("f\n", lookup);
    fclose(lookup);
    output_finish();
    return 0;
}
