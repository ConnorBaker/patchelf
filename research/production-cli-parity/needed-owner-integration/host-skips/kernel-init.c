#include <elf.h>
#include <errno.h>
#include <limits.h>
#include <string.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/reboot.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

static void run(const char *path, int probe) {
    int fd[2], status;
    if (pipe(fd) < 0) exit(2);
    pid_t child = fork();
    if (child == 0) {
        dup2(fd[1], STDOUT_FILENO);
        close(fd[0]);
        close(fd[1]);
        execl(path, path, (char *)NULL);
        _exit(126);
    }
    close(fd[1]);
    /* One ELF program table (at most 64 KiB) plus auxiliary scalars. */
    unsigned char buf[65536 + 64] = {0};
    ssize_t n = 0, bytes;
    while ((bytes = read(fd[0], buf+n, sizeof(buf)-n)) > 0) n += bytes;
    close(fd[0]);
    if (waitpid(child, &status, 0) < 0) exit(3);
    printf("RESULT %s %s status=%d bytes=%d", probe ? "aux" : "glibc",
           path, status, (int)n);
    if (probe && n != 128) {
        printf(" raw=");
        for (ssize_t i = 0; i < n; ++i) printf("%02x", buf[i]);
    } else if (probe && n == 128) {
        uint64_t addr;
        uint32_t first;
        __builtin_memcpy(&addr, buf, sizeof(addr));
        __builtin_memcpy(&first, buf+8, sizeof(first));
        printf(" AT_PHDR=%#lx first=%#x", (unsigned long)addr, first);
    } else if (!probe) printf(" stdout=%.*s", (int)n, buf);
    putchar('\n');
}

static int run_manifest(int probe) {
    FILE *f = fopen("/targets", "r");
    if (!f) return 1;
    char path[PATH_MAX];
    while (fgets(path, sizeof(path), f)) {
        path[strcspn(path, "\n")] = 0;
        run(path, probe);
    }
    int err = ferror(f);
    fclose(f);
    return err;
}

int main(void) {
    struct utsname name;
    setbuf(stdout, NULL);
    if (uname(&name) < 0) return 2;
    printf("GUEST %s %s %s\n", name.sysname, name.release, name.machine);
    if (run_manifest(0)) return 3;
    if (rename("/probe", "/lib64/ld-linux-x86-64.so.2") < 0) return 4;
    if (run_manifest(1)) return 5;
    puts("DONE");
    reboot(RB_POWER_OFF);
    return 1;
}
