/* Exception definitions and constructors are copied verbatim into this translation unit. */
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "sail.h"
/*GENERATED*/
_Static_assert(sizeof(enum kind_zexception) == 4, "tag");
_Static_assert(offsetof(struct zexception, kind) == 0, "tag offset");
_Static_assert(offsetof(struct zexception, variants) == 8, "alignment");
_Static_assert(sizeof(struct zexception) == 16, "exception size");

static int assign(struct zexception *out, unsigned i, bool value) {
  switch (i) {
    case 0: zError_ConstrainedUnpredictable(out, UNIT); break;
    case 1: zError_ExceptionTaken(out, UNIT); break;
    case 2: zError_ImplementationDefined(out, "impl"); break;
    case 3: zError_ReservedEncoding(out, UNIT); break;
    case 4: zError_SError(out, value); break;
    case 5: zError_See(out, "SEE"); break;
    case 6: zError_Undefined(out, UNIT); break;
    case 7: zError_Unpredictable(out, UNIT); break;
    default: return 0;
  }
  return 1;
}

static int holds(const struct zexception *p, unsigned i, bool value) {
  const unsigned char *raw = (const unsigned char *)p;
  if (raw[0] != i || raw[1] || raw[2] || raw[3]) return 0;
  switch (i) {
    case 2: return !strcmp(p->variants.zError_ImplementationDefined, "impl");
    case 4: return p->variants.zError_SError == value;
    case 5: return !strcmp(p->variants.zError_See, "SEE");
    default: return 1;
  }
}

int main(void) {
  unsigned count = 0;
  for (unsigned i = 0; i < 8; ++i) {
    for (unsigned j = 0; j < 8; ++j) {
      for (unsigned v = 0; v < 2; ++v) {
        struct zexception previous, source;
        CREATE(zexception)(&previous);
        CREATE(zexception)(&source);
        if (!assign(&previous,i,!v) || !holds(&previous,i,!v)) return 1;
        if (!assign(&source,j,v) || !holds(&source,j,v)) return 2;
        COPY(zexception)(&previous,source);
        if (j == 2 && previous.variants.zError_ImplementationDefined ==
                      source.variants.zError_ImplementationDefined) return 3;
        if (j == 5 && previous.variants.zError_See == source.variants.zError_See) return 4;
        KILL(zexception)(&source);
        if (!holds(&previous,j,v)) return 5;
        KILL(zexception)(&previous);
        ++count;
      }
    }
  }
  printf("tags %u\n",count);
  return 0;
}
