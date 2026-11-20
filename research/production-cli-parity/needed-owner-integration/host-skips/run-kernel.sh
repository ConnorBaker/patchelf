#!/bin/sh
# Build an initramfs from probe.py's actual four files and run Linux under system TCG.
set -eu
if [ "$#" -lt 9 ] || [ "$#" -gt 10 ]; then
    echo "usage: $0 PROBE_WORK CROSS_CC SYSROOT QEMU_SYSTEM BIOS QEMU_DATA KERNEL FRESH_WORK QEMU_MODULE_DIR [WRITER_OUTPUT_OR_DIRECTORY]" >&2
    exit 2
fi
probe=$(realpath "$1"); cc=$(realpath "$2"); sysroot=$(realpath "$3")
qemu=$(realpath "$4"); bios=$(realpath "$5"); data=$(realpath "$6"); kernel=$(realpath "$7")
work=$(realpath -m "$8"); modules=$(realpath "$9")
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
mkdir "$work"; mkdir -p "$work/image"/dev "$work/image"/lib64 "$work/image"/lib
"$cc" -static -O2 "$here/kernel-init.c" -o "$work/image/init"
for input in source upstream candidate repaired; do cp "$probe/$input" "$work/image/$input"; done
printf '/%s\n' source upstream candidate repaired > "$work/image/targets"
if [ "$#" -eq 10 ]; then
    if [ -d "${10}" ]; then
        mkdir "$work/image/variants"
        for file in "${10}"/*; do
            test -f "$file"
            name=$(basename "$file")
            cp "$file" "$work/image/variants/$name"
            printf '/variants/%s\n' "$name" >> "$work/image/targets"
        done
    else
        cp "${10}" "$work/image/writer"
        printf '/writer\n' >> "$work/image/targets"
    fi
fi
cp "$probe/probe-root/lib64/ld-linux-x86-64.so.2" "$work/image/probe"
cp "$sysroot/lib/ld-linux-x86-64.so.2" "$work/image/lib64/"
cp "$sysroot/lib/libc.so.6" "$work/image/lib/"
(
    cd "$work/image"
    fakeroot sh -ec 'mknod dev/console c 5 1; mknod dev/null c 1 3; find . -print0 | cpio --null -o -H newc'
) | gzip -1 > "$work/initramfs.gz"
QEMU_MODULE_DIR="$modules" timeout 300 "$qemu" -machine pc,accel=tcg -cpu max -smp 1 -m 384 \
    -nodefaults -nographic -serial stdio -monitor none -no-reboot -L "$data" -bios "$bios" \
    -kernel "$kernel" -initrd "$work/initramfs.gz" \
    -append 'console=ttyS0,115200 rdinit=/init panic=-1' > "$work/boot.log" 2>&1
grep -F 'DONE' "$work/boot.log"
