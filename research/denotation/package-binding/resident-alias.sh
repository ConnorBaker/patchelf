#!/usr/bin/env bash
# A file found for one NEEDED name can satisfy a later name through its SONAME.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cat > app.c <<'C'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
extern int first(void), second(void);
int main(void) {
    void *b = dlopen("libB.so", RTLD_NOW | RTLD_NOLOAD);
    if (!b) return 1;
    int (*on_b)(void) = dlsym(b, "second");
    Dl_info info;
    if (!on_b || !dladdr((void *)on_b, &info)) return 2;
    const char *slash = strrchr(info.dli_fname, '/');
    printf("%d %d %d %s\n", first(), second(), on_b(), slash ? slash + 1 : info.dli_fname);
    return 0;
}
C
echo 'int first(void) { return 11; }' > a.c
echo 'int second(void) { return 53; }' > b.c
cc -shared -fPIC -Wl,-soname,libA.so a.c -o libA.so
cc -shared -fPIC -Wl,-soname,libB.so b.c -o libB.so
cc app.c -L. -lA -lB -ldl '-Wl,-rpath,$ORIGIN' -o app
test "$(readelf -Wd app | sed -n 's/.*NEEDED.*\[\(lib[AB]\.so\)\].*/\1/p' | paste -sd ' ')" = 'libA.so libB.so'
echo 'int second(void) { return 79; }' >> a.c
for alias in A B; do
    cc -shared -fPIC -Wl,-soname,lib"$alias".so a.c -o libA.so
    got=$(env -u LD_PRELOAD -u LD_LIBRARY_PATH ./app)
    case "$alias" in
        A) test "$got" = '11 79 53 libB.so' ;;
        B) test "$got" = '11 79 79 libA.so' ;;
    esac
    echo "SONAME lib$alias.so -> $got"
done
