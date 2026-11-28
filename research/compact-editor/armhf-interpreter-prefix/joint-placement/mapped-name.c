#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

/* The test linker puts this terminating NUL at the last byte of a page. */
static const char mapped[] __attribute__((section(".wire"),aligned(1))) =
    "/wire/mapped-guest-loader.so";

static int visit(struct dl_phdr_info *info, size_t size, void *found) {
    if (!strcmp(info->dlpi_name, mapped))
        *(int *)found = 1;
    return 0;
}

int main(void) {
    int found = 0;
    unsigned char resident;
    long page = sysconf(_SC_PAGESIZE);
    void *end = (void *) (mapped + sizeof(mapped));
    dl_iterate_phdr(visit, &found);
    if ((uintptr_t)end % page || mincore(end, page, &resident) != -1 || errno != ENOMEM)
        return 2;
    printf("%d %d\n", found, dlopen(mapped, RTLD_LAZY | RTLD_NOLOAD) != NULL);
}
