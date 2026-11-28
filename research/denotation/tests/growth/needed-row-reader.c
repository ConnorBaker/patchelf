/* Build as a preload DSO for upstream property case 3 at seed 2085591.
   The subscribers keep the original virtual addresses across both ADD layouts. */
#define _GNU_SOURCE
#include <link.h>
#include <stdint.h>
#include <stdio.h>

static int read_main(struct dl_phdr_info *image, size_t size, void *data)
{
    (void)size;
    (void)data;
    if (image->dlpi_name[0] != '\0')
        return 0;

    const uintptr_t base = image->dlpi_addr;
    const volatile unsigned char *path_tag = (const void *)(base + 0x11050);
    const volatile unsigned char *stop_operand = (const void *)(base + 0x111f9);
    fprintf(stderr, "BYTES %u %u\n", (unsigned)*path_tag, (unsigned)*stop_operand);
    return 1;
}

__attribute__((constructor)) static void read_subscribers(void)
{
    dl_iterate_phdr(read_main, NULL);
}
