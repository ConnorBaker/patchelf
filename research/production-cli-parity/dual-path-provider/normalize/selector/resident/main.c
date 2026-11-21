#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>

extern int resident_choice(void);

static int report(struct dl_phdr_info *info, size_t size, void *arg)
{
    if (strstr(info->dlpi_name, "libordered_choice.so") || strstr(info->dlpi_name, "explicit.so"))
        puts(info->dlpi_name);
    return 0;
}

int main(void)
{
    printf("%d\n", resident_choice());
    dl_iterate_phdr(report, NULL);
    return 0;
}
