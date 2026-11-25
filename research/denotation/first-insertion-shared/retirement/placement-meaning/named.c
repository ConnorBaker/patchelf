#include <elf.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>

typedef void (*Finalizer)(void);
static void watched(void) {}
static Finalizer watched_cell __attribute__((used, section(".fini_array"))) = watched;

int exported_api(void) { return 42; }

int main(int argc, char **argv)
{
    const ElfW(Phdr) *ph = (void *)getauxval(AT_PHDR);
    const ElfW(Dyn) *dynamic = NULL;
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i)
        if (ph[i].p_type == PT_DYNAMIC) dynamic = (void *)ph[i].p_vaddr;
    if (!dynamic) return 2;
    int same_root = dynamic == _DYNAMIC;
    Finalizer *array = NULL, *elected = NULL;
    size_t n = 0;
    for (; dynamic->d_tag != DT_NULL; ++dynamic) {
        if (dynamic->d_tag == DT_FINI_ARRAY) array = (void *)dynamic->d_un.d_ptr;
        if (dynamic->d_tag == DT_FINI_ARRAYSZ) n = dynamic->d_un.d_val / sizeof(Finalizer);
    }
    if (!array) return 3;
    size_t matches = 0;
    for (size_t i = 0; i < n; ++i) {
        if (array[i] == watched) {
            elected = &array[i];
            ++matches;
        }
    }
    if (matches != 1) return 4;
    printf("result=%d same_cell=%d same_target=%d same_root=%d\n", exported_api(), elected == &watched_cell,
           *elected == watched_cell, same_root);
    if (!same_root) return 72;
    if (argc == 2 && strcmp(argv[1],"--skip-cell-check") == 0) return 0;
    return elected == &watched_cell ? 0 : 71;
}
