#if defined(__clang__)
/* After inlining, clang may attribute an unroll miss to any calling function.
   Keep optimization diagnostics visible, including in the -Werror native recipe. */
#pragma clang diagnostic warning "-Wpass-failed"
#define MK_UNROLL_LOOP _Pragma("clang loop unroll(full)")
#elif defined(__GNUC__) && __GNUC__ >= 8
#define MK_UNROLL_LOOP _Pragma("GCC unroll 64")
#else
#define MK_UNROLL_LOOP
#endif
