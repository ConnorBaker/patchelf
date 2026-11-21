#include <stddef.h>

unsigned char package_zero[1U << 21] __attribute__((aligned(65536)));

unsigned package_get(size_t index)
{
    return package_zero[index];
}
