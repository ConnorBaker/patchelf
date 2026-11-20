#!/bin/sh
# Arguments refer to immutable upstream files, the x86 fixtures and extracted tools.
set -eu
if [ "$#" -ne 8 ]; then
    echo "usage: $0 UPSTREAM_TESTS FIXTURES EDITOR QEMU X86_SYSROOT STRIP TOOL_LIBS FRESH_WORK" >&2
    exit 2
fi
src=$(realpath "$1")
fixtures=$(realpath "$2")
editor=$(realpath "$3")
qemu=$(realpath "$4")
sysroot=$(realpath "$5")
strip=$(realpath "$6")
tool_libs=$(realpath "$7")
work=$(realpath -m "$8")
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
mkdir "$work"
cd "$work"
mkdir bin src tests
ln -s "$editor" src/patchelf
for f in libfoo.so libbar.so libmany-syms.so main-no-pie main-no-pie-rpath many-syms-no-pie notes-after-interp; do
    cp "$fixtures/$f" tests/
done
cc -shared -fPIC "-DQEMU=\"$qemu\"" "-DROOT=\"$sysroot\"" "$here/guest-exec.c" -ldl -o guest-exec.so
cc -static "-DQEMU=\"$qemu\"" "-DROOT=\"$sysroot\"" "$here/guest-rtld.c" -o bin/guest-rtld
cat > bin/uname <<'SH'
#!/bin/sh
if [ "$1" = -m ]; then echo "${GUEST_MACHINE:-x86_64}"; else exec /usr/bin/uname "$@"; fi
SH
cat > bin/ln <<'SH'
#!/bin/sh
if [ "$1" = -s ] && [ "$2" = /lib64/ld-linux-x86-64.so.2 ]; then
    exec /bin/ln -s "$X86_ROOT/lib/ld-linux-x86-64.so.2" "$3"
fi
exec /bin/ln "$@"
SH
cat > bin/strip <<'SH'
#!/bin/sh
LD_LIBRARY_PATH="$X86_TOOL_LIBS" exec "$X86_STRIP" "$@"
SH
sed "s,^RTLDLIST=.*,RTLDLIST=$work/bin/guest-rtld," /usr/bin/ldd > bin/ldd
chmod +x bin/*
export X86_ROOT="$sysroot" X86_TOOL_LIBS="$tool_libs" X86_STRIP="$strip" srcdir="$src"
export LD_PRELOAD="$work/guest-exec.so" PATH="$work/bin:$PATH"
cd tests
for case in executable-header-rewrite executable-page-growth header-load-pht-growth strip-gap-rewrite short-first-segment; do
    machine=x86_64
    if [ "$case" = short-first-segment ]; then machine=amd64; fi
    status=0
    GUEST_MACHINE="$machine" sh -e "$src/$case.sh" > "$work/$case.log" 2>&1 || status=$?
    echo "$status" > "$work/$case.status"
    test "$status" -eq 0 || exit "$status"
done
# Ensure the final ldd reached the target loader and could see the added entry.
grep -F 'libXcursor.so.1' "$work/short-first-segment.log" > /dev/null
