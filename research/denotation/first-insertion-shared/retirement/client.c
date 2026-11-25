#include <elf.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/auxv.h>
#include <zlib.h>

static ElfW(Dyn) *find(ElfW(Dyn) *table, long tag)
{
    for (; table->d_tag != DT_NULL; ++table)
        if (table->d_tag == tag)
            return table;
    return NULL;
}

int main(void)
{
    const ElfW(Phdr) *ph = (void *)getauxval(AT_PHDR);
    unsigned n = getauxval(AT_PHNUM);
    for (; n && ph->p_type != PT_DYNAMIC; --n, ++ph) {}
    if (!n) return 2;
    ElfW(Dyn) *active = (void *)ph->p_vaddr;
    ElfW(Dyn) *old_debug = find(_DYNAMIC, DT_DEBUG), *new_debug = find(active, DT_DEBUG);
    ElfW(Dyn) *old_flags = find(_DYNAMIC, DT_FLAGS_1), *new_flags = find(active, DT_FLAGS_1);
    static const unsigned char compressed[] = {120,156,75,204,75,206,200,47,226,2,0,11,12,2,134};
    unsigned char result[8] = {0};
    unsigned long used = sizeof(result)-1, input = sizeof(compressed);
    if (uncompress2(result,&used,compressed,&input) || input != sizeof(compressed)) return 3;
    printf("%s %sdebug=%d/%d same_slot=%d path=%d/%d flags=%ld/%ld prefix=%u/%u\n",
           zlibVersion(), result, old_debug && old_debug->d_un.d_ptr != 0,
           new_debug && new_debug->d_un.d_ptr != 0, old_debug == new_debug,
           !!find(_DYNAMIC, DT_RUNPATH), !!find(active, DT_RUNPATH),
           old_flags ? old_flags->d_un.d_val : 0, new_flags ? new_flags->d_un.d_val : 0,
           *(volatile unsigned char *)((uintptr_t)_DYNAMIC-16),
           *(volatile unsigned char *)((uintptr_t)_DYNAMIC-32));
    return 0;
}
