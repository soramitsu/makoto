/* Read both stores before and after each change. The original linked
   list functions are supplied by the selected runtime. */
#include "sail.h"
#include "rts.h"
#include <stdio.h>

static int snapshot(uint64_t a) {
    uint64_t data = read_mem(a);
    if (data > 255) return 2;
    return putchar((int)data)==EOF || putchar(read_tag_bool(a))==EOF;
}
int main(void) {
    uint64_t triple[3];
    while(fread(triple, sizeof triple, 1, stdin)==1) {
        uint64_t op=triple[0], a=triple[1], v=triple[2];
        if(snapshot(a)) return 3;
        if(op==1) write_mem(a,v);
        else if(op==2) {
            if(v>1 || write_tag_bool(a,v!=0)!=UNIT) return 4;
        } else if(op!=0) return 5;
        if(snapshot(a) || snapshot(a+1) || snapshot(a-1) ||
           snapshot(a^UINT64_C(0x1000000))) return 6;
    }
    return !feof(stdin) || fflush(stdout)!=0;
}
