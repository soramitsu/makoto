#include "local_output_observe.c"

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const char *edit = argv[1];
    if (!strcmp(edit, "path")) { fopen("unknown.log", "a"); return 2; }
    if (!strcmp(edit, "first")) { fopen("lookup.log", "a"); return 2; }
    if (!strcmp(edit, "standard")) { fclose(stdout); return 2; }
    FILE *p = fopen("plain.search", "w");
    FILE *l = fopen("lookup.log", "w");
    if (!strcmp(edit, "duplicate")) { fopen("plain.search", "a"); return 2; }
    if (!strcmp(edit, "fragment")) { fputc('!', l); fclose(l); return 2; }
    FILE *t = fopen("transfer.log", "a");

    // Begin two lines, finish three others first, then close the two lines.
    int count = 0;
    printf("a%d", ++count);
    fprintf(p, "b%d", ++count);
    if (count != 2) return 2;
    fputs("c\n", stderr);
    fwrite("x\ny\n", 2, 2, t);
    putchar('d');
    putchar('\n');
    fputc('e', l);
    fputc('\n', l);
    fputs("f\n", p);
    fclose(l);
    fclose(t);
    if (strcmp(edit, "unclosed")) fclose(p);

    l = fopen("lookup.log", !strcmp(edit, "truncate") ? "w" : "a");
    fputs("g\n", l);
    fclose(l);
    if (!strcmp(edit, "unfinished")) printf("!");
    if (!strcmp(edit, "format")) { printf("%5000s", "!"); return 2; }
    if (!strcmp(edit, "line")) {
        for (int i = 0; i < 4097; ++i) putchar('!');
        return 2;
    }
    if (!strcmp(edit, "journal")) {
        for (int i = 0; i < 140000; ++i) putchar('\n');
        return 2;
    }
    output_finish();
    return 0;
}
