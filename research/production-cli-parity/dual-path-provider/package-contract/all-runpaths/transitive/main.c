#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>

extern int from_bridge(void);
static int report(struct dl_phdr_info *info, size_t size, void *arg)
{
    if (strstr(info->dlpi_name, "libordbridge.so") || strstr(info->dlpi_name, "libordchild.so"))
        puts(info->dlpi_name);
    return 0;
}
int main(void)
{
    printf("%d\n", from_bridge());
    dl_iterate_phdr(report, NULL);
    return 0;
}
