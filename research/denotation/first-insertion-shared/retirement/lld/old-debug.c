#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor)) static void inspect_original_debug(void)
{
    const char *argument = getenv("ORIGINAL_DEBUG_SLOT");
    if (!argument) abort();
    const volatile uint64_t *original = (const void *)(uintptr_t)strtoull(argument, NULL, 0);
    fprintf(stderr, "retired_marker=%d\n", *original == UINT64_C(0x5a5a5a5a5a5a5a5a));
}
