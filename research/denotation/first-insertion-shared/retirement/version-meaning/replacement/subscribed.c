#include <elf.h>
#include <stdio.h>
#include <stdlib.h>

extern const volatile unsigned long subscribed_tag;

__attribute__((constructor)) static void check_original_word(void)
{
    unsigned long tag = subscribed_tag;
    fprintf(stderr, "subscribed_tag=%lu\n", tag);
    if (tag != DT_BIND_NOW) _Exit(71);
}
