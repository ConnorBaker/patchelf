#include <lean/lean.h>
#include <stdio.h>
#include <time.h>

extern void lean_initialize_runtime_module(void);
extern uint8_t l_Patchelf_Elf_instDecidableEqDynTag(lean_object *, lean_object *);

int main(int argc, char **argv) {
    lean_initialize_runtime_module();
    lean_object *named[17];
    for (unsigned i = 0; i < 17; ++i) named[i] = lean_box(i);
    const int equal = argc == 2 && argv[1][0] == 'e';
    unsigned hits = 0;
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (unsigned i = 0; i < 8000000; ++i)
        hits += l_Patchelf_Elf_instDecidableEqDynTag(named[i % 17], named[equal ? i % 17 : (i / 17) % 17]);
    clock_gettime(CLOCK_MONOTONIC, &b);
    double duration = (b.tv_sec - a.tv_sec) + (b.tv_nsec - a.tv_nsec) / 1e9;
    printf("%u %.9f\n", hits, duration);
    return hits == (equal ? 8000000u : 470588u) ? 0 : 1;
}
