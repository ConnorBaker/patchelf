#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>

struct observation {
    const char *path;
    Elf64_Xword flags;
    Elf64_Sxword tag;
};

static struct observation read_table(uintptr_t bias, const Elf64_Dyn *table)
{
    uintptr_t strings = 0;
    Elf64_Xword index = 0;
    struct observation seen = {0};
    for (const Elf64_Dyn *p = table; p->d_tag != DT_NULL; ++p) {
        if (p->d_tag == DT_STRTAB) strings = p->d_un.d_ptr;
        if (p->d_tag == DT_FLAGS_1) seen.flags = p->d_un.d_val;
        if (p->d_tag == DT_RUNPATH || p->d_tag == DT_RPATH) {
            seen.tag = p->d_tag;
            index = p->d_un.d_val;
        }
    }
    if (seen.tag) seen.path = (const char *)(strings + (strings < bias ? bias : 0) + index);
    return seen;
}

#ifdef FREESTANDING
extern const Elf64_Ehdr __ehdr_start __attribute__((visibility("hidden")));
extern const Elf64_Dyn _DYNAMIC[] __attribute__((visibility("hidden")));

void _start(void)
{
    struct observation seen = read_table((uintptr_t)&__ehdr_start, _DYNAMIC);
    const char *expected = "$ORIGIN/lib", *path = seen.path;
    while (path && *path && *path == *expected) { ++path; ++expected; }
    register long result asm("x0") = 40 + (path && *path == *expected) +
        2 * ((seen.flags & DF_1_NODEFLIB) != 0);
    register long exit_call asm("x8") = 93;
    asm volatile("svc 0" : : "r"(result), "r"(exit_call) : "memory");
    __builtin_unreachable();
}
#else
#include <link.h>
#include <stdio.h>

static void report(const char *root, uintptr_t bias, const Elf64_Dyn *table)
{
    struct observation seen = read_table(bias, table);
    printf("%s %#lx %ld %#lx %s\n", root, (uintptr_t)table - bias,
           seen.tag, seen.flags, seen.path ? seen.path : "(absent)");
}

static int loader(struct dl_phdr_info *info, size_t size, void *data)
{
    (void)size;
    (void)data;
    if (info->dlpi_addr != _r_debug.r_ldbase) return 0;
    for (struct link_map *m = _r_debug.r_map; m; m = m->l_next)
        if (m->l_addr == info->dlpi_addr) {
            report("link_map", m->l_addr, m->l_ld);
            for (int j = 0; j < info->dlpi_phnum; ++j)
                if (info->dlpi_phdr[j].p_type == PT_DYNAMIC) {
                    report("program_header", m->l_addr,
                           (const Elf64_Dyn *)(m->l_addr + info->dlpi_phdr[j].p_vaddr));
                    return 1;
                }
        }
    return 0;
}

int main(void) { return dl_iterate_phdr(loader, NULL) == 1 ? 0 : 70; }
#endif
