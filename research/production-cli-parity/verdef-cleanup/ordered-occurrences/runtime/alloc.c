#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
extern int printf(const char *, ...);

static uint64_t calls[2], bytes[2];
static int enabled;
#ifdef COUNT_ALLOC
void *__real_mi_malloc(size_t);
void *__real_mi_malloc_small(size_t);
void *__wrap_mi_malloc(size_t n) {
    if (enabled) { calls[0]++; bytes[0] += n; }
    return __real_mi_malloc(n);
}
void *__wrap_mi_malloc_small(size_t n) {
    if (enabled) { calls[1]++; bytes[1] += n; }
    return __real_mi_malloc_small(n);
}
#endif
lean_obj_res bench_reset(lean_obj_arg world) {
    calls[0] = calls[1] = bytes[0] = bytes[1] = 0;
    enabled = 1;
    return lean_io_result_mk_ok(lean_box(0));
}
lean_obj_res bench_report(lean_obj_arg world) {
    enabled = 0;
    printf("%llu %llu %llu %llu\n", (unsigned long long)calls[0],
           (unsigned long long)bytes[0], (unsigned long long)calls[1],
           (unsigned long long)bytes[1]);
    return lean_io_result_mk_ok(lean_box(0));
}
