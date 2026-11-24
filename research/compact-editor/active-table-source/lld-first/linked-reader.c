#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>

int exported_api(void) { return 42; }

static const char *runpath(const ElfW(Dyn) *table) {
    const char *strings = NULL;
    size_t offset = 0;
    int found = 0;
    for (; table->d_tag != DT_NULL; ++table) {
        if (table->d_tag == DT_STRTAB)
            strings = (const char *)table->d_un.d_ptr;
        if (table->d_tag == DT_RUNPATH) {
            offset = table->d_un.d_val;
            found = 1;
        }
    }
    return found && strings ? strings + offset : "";
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const ElfW(Phdr) *ph = (const ElfW(Phdr) *)getauxval(AT_PHDR);
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i) {
        if (ph[i].p_type != PT_DYNAMIC) continue;
        const ElfW(Dyn) *active = (const ElfW(Dyn) *)ph[i].p_vaddr;
        const char *linked_path = runpath(_DYNAMIC);
        const char *active_path = runpath(active);
        printf("linked_table=%p active_table=%p linked=%s active=%s value=%d\n",
               (const void *)_DYNAMIC, (const void *)active, linked_path, active_path, exported_api());
        return strcmp(linked_path, argv[1]) != 0 || strcmp(active_path, argv[1]) != 0;
    }
    return 2;
}
