"""Observe the main program's elected program headers and BSS after a growing edit."""
import shutil
import struct
import subprocess


GUEST = r"""
#define _GNU_SOURCE
#include <fcntl.h>
#include <link.h>
#include <string.h>
#include <sys/auxv.h>
#include <unistd.h>
extern int package_value(void);
static volatile unsigned char zero[24576];
static int check(struct dl_phdr_info *info, size_t size, void *arg) {
    ElfW(Ehdr) h;
    int fd = open("/proc/self/exe", O_RDONLY);
    if (fd < 0 || pread(fd, &h, sizeof h, 0) != sizeof h || !h.e_phnum) return -1;
    ElfW(Phdr) on_disk[h.e_phnum];
    size_t n = sizeof on_disk;
    if (pread(fd, on_disk, n, h.e_phoff) != n || close(fd) ||
        getauxval(AT_PHDR) != (uintptr_t)info->dlpi_phdr ||
        getauxval(AT_PHENT) != sizeof on_disk[0] || getauxval(AT_PHNUM) != h.e_phnum ||
        info->dlpi_phnum != h.e_phnum || memcmp(info->dlpi_phdr, on_disk, n)) return -1;
    for (int i = 0; i < h.e_phnum; ++i) {
        ElfW(Phdr) p = on_disk[i];
        if (p.p_type == PT_PHDR && (p.p_vaddr + info->dlpi_addr != getauxval(AT_PHDR) ||
            p.p_offset != h.e_phoff || p.p_filesz != n || p.p_memsz != n)) return -1;
    }
    return 1;
}
int main(void) {
    if (dl_iterate_phdr(check, 0) != 1) return 101;
    for (size_t i = 0; i < sizeof zero; i++) if (zero[i]) return 102;
    return package_value();
}
"""


def headers(file):
    data = file.read_bytes()
    start, = struct.unpack_from('<Q', data, 32)
    stride, count = struct.unpack_from('<HH', data, 54)
    assert stride == 56
    return start, [struct.unpack_from('<IIQQQQQQ', data, start+i*stride) for i in range(count)]


def readable_header(editor, work, run):
    # At 8 KiB the RX segment supplies the old header page. At 16–64 KiB
    # the RW segment does. All three segments map the same byte origins.
    script = work / 'readable-header.ld'
    script.write_text("""PHDRS {
      head PT_LOAD FILEHDR PHDRS FLAGS(4); code PT_LOAD FLAGS(5);
      data PT_LOAD FLAGS(6); dyn PT_DYNAMIC FLAGS(6);
    }
    SECTIONS {
      . = SIZEOF_HEADERS;
      .gnu.hash : { *(.gnu.hash) } :head
      .dynsym : { *(.dynsym) } :head
      .dynstr : { *(.dynstr) } :head
      .pad : { . = ALIGN(4096); } :head
      .text : { *(.text*) } :code
      .eh_frame : { *(.eh_frame) } :code
      .pad2 : { . = ALIGN(4096); } :code
      .dynamic : { *(.dynamic) } :data :dyn
    }""")
    src = work / 'readable-header.so'
    run(['cc', '-shared', '-nostdlib', '-fPIC', '-fuse-ld=bfd', '-x', 'c', '-',
         f'-Wl,-T,{script},-z,max-page-size=4096,--build-id=none', '-o', src],
        data='int linked_value(void) { return 31; }')
    pos, rows = headers(src)
    assert [(r[2], r[3]) for r in rows if r[0] == 1] == [(0,0),(4096,4096),(8192,8192)]
    edited = work / 'with-runpath.so'
    run([editor, '--set-rpath', '$ORIGIN', '--output', edited, src])
    assert run([editor, '--print-rpath', edited]).stdout == '$ORIGIN\n'
    for lib in (src, edited):
        assert run(['python3', '-c', 'import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).linked_value())', lib]).stdout == '31\n'
    code = next(i for i,r in enumerate(rows) if r[:2] == (1,5))
    other = work / 'different-header.so'
    original = src.read_bytes()
    for mode in ('different origin', 'unreadable'):
        b = bytearray(original)
        if mode == 'unreadable':
            struct.pack_into('<I', b, pos+56*code+4, 1)
        else:
            start = rows[code][2]
            shifted = 65536+start
            b.extend(bytes(shifted-len(b)) + original[start:start+rows[code][5]])
            struct.pack_into('<Q', b, pos+56*code+8, shifted)
        other.write_bytes(b)
        edited.write_bytes(b'sentinel')
        error = run([editor, '--set-rpath', '$ORIGIN', '--output', edited, other], ok=False)
        assert error.returncode == 1 and 'original mapped header and PHT disagree' in error.stderr
        assert edited.read_bytes() == b'sentinel'


def check(editor, work, run, readelf, dynamic, old, new):
    readable_header(editor, work, run)
    path = '$ORIGIN/../lib' + ':/unused/pht' * 350
    for name, flags, omit_phdr in [('pie', ['-fPIE', '-pie'], False), ('exec', ['-no-pie'], True)]:
        package = work / ('pht-' + name)
        (package / 'bin').mkdir(parents=True)
        lib = package / 'lib'
        lib.mkdir()
        for donor, soname in [('old', old), ('new', new)]:
            shutil.copyfile(work / donor / soname, lib / soname)
        source = package / 'bin' / 'original'
        run(['cc', '-fuse-ld=bfd', *flags, '-x', 'c', '-', '-x', 'none', f'-Wl,-rpath,{path}',
             f'-L{lib}', '-lfirst', '-o', source], data=GUEST)
        pos, original = headers(source)
        if omit_phdr:
            # Leave all LOAD mappings intact and exercise the optional PT_PHDR declaration.
            index, = [i for i, row in enumerate(original) if row[0] == 6]
            with source.open('r+b') as f:
                f.seek(pos + 56*index)
                f.write(bytes(4))
            pos, original = headers(source)
        invoke = lambda f: subprocess.run([f], cwd=work, env={'LC_ALL': 'C'}, capture_output=True)
        assert invoke(source).returncode == 17 and any(p[0] == 1 and p[6]-p[5] >= 24576 for p in original)
        pool = dynamic(source.read_bytes())[0]
        assert len(pool) > 4096 and new.encode()+b'\0' not in pool
        out = package / 'bin' / 'edited'
        run([editor, '--replace-needed', old, new, '--output', out, source])
        new_pos, result = headers(out)
        assert new_pos >= source.stat().st_size and len(result) == len(original)+1
        assert [p for p in result if p[0] == 1][:-1] == [p for p in original if p[0] == 1]
        added = result[-1]
        assert added[:3] == (1, 4, new_pos) and added[5] >= 56*len(result) + len(pool)
        image = out.read_bytes()
        fresh, words, section = dynamic(image)
        va, off, n = struct.unpack_from('<QQQ', image, section+16)
        assert n == len(fresh) and va == added[3] + (off-new_pos)
        assert new_pos + 56*len(result) <= off and off+n <= new_pos + added[5]
        assert [struct.unpack_from('<Q', image, words[t][0])[0] for t in [5, 10]] == [va, n]
        assert readelf(out)[:2] == ([new if s == old else s for s in readelf(source)[0]], [path])
        (lib / old).unlink()
        moved = package.rename(work / ('moved-' + name))
        assert invoke(moved / 'bin' / 'edited').returncode == 29
        (moved / 'lib' / new).unlink()
        assert new.encode() in invoke(moved / 'bin' / 'edited').stderr
