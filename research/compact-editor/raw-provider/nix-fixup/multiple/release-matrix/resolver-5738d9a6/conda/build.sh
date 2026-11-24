set -eu
mkdir -p "$PREFIX/lib" "$PREFIX/bin"
cat > export.map <<'MAP'
CONDAANSWER_1 { global: package_answer; local: *; };
MAP
printf '%s\n' 'int package_answer(void) { return 73; }' | /usr/bin/cc -x c - -fPIC -shared \
    -Wl,--version-script=export.map -Wl,-soname,libcondaanswer.so.1 -o "$PREFIX/lib/libcondaanswer.so.1"
cat > app.c <<'C'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
extern int package_answer(void);
int main(void) {
    void *version = dlvsym(RTLD_DEFAULT, "package_answer", "CONDAANSWER_1");
    Dl_info info;
    char path[PATH_MAX];
    if (!version || !dladdr(version, &info) || !realpath(info.dli_fname, path)) return 1;
    printf("%s\n", path);
    return package_answer();
}
C
/usr/bin/cc app.c "$PREFIX/lib/libcondaanswer.so.1" -ldl -Wl,-rpath,"$PREFIX/lib" -o "$PREFIX/bin/condaanswer"
set +e
owner=$("$PREFIX/bin/condaanswer")
status=$?
set -e
test "$status" = 73
test "$owner" = "$PREFIX/lib/libcondaanswer.so.1"
