"""Run the official AArch64 no-rpath with an empty registered loader name on either side of the BSS boundary."""
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

# The main executable's PT_INTERP wire and the loader's registered name are separate observations.
OBSERVER = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <sys/auxv.h>
static int nominal(struct dl_phdr_info *i, size_t size, void *arg) {
    if (i->dlpi_name[0]) return 0;
    for (int k=0; k<i->dlpi_phnum; ++k) {
        const ElfW(Phdr) *p=&i->dlpi_phdr[k];
        if (p->p_type==PT_INTERP)
            printf("first %u\n", *(const unsigned char *)(i->dlpi_addr+p->p_vaddr));
    }
    return 1;
}
__attribute__((constructor)) static void reader(void) {
    dl_iterate_phdr(nominal, NULL);
    const ElfW(Addr) base=getauxval(AT_BASE);
    for (struct link_map *m=_r_debug.r_map; m; m=m->l_next)
        if (m->l_addr==base) printf("name [%s]\n",m->l_name);
    const char *names[]={"/lib/ld-linux-aarch64.so.1","ld-linux-aarch64.so.1","Z","G"};
    for (int i=0; i<4; i++) {
        void *d=dlopen(names[i], RTLD_NOLOAD|RTLD_NOW);
        struct link_map *m=NULL;
        int found=d && dlinfo(d,RTLD_DI_LINKMAP,&m)==0 && m->l_addr==base;
        printf("lookup %s %d\n",names[i],found);
        if (d) dlclose(d);
    }
}
"""
LOADER = b"/lib/ld-linux-aarch64.so.1"
REQUEST = (b"/foo:/bar:/" + b"x"*4335)[:4335]


def check(original, tools, work):
    data = original.read_bytes()
    assert hashlib.sha256(data).hexdigest() == "c3f9ea25c220656aeaba12eacda4b49349a244b1ef6ab1a3ea2676d313b20963"
    start, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    programs = [(p, struct.unpack_from("<II6Q", data, p)) for p in range(start,start+count*stride,stride)]
    (slot, interp), = [(i,p) for i,p in programs if p[0] == 3]
    (load_at,load), = [(at,p) for at,p in programs if p[0] == 1 and p[5] < p[6] and p[1] & 2]
    edge = load[3] + load[5]
    assert edge == 0x20010 and data[interp[2]:interp[2]+interp[5]] == LOADER+b"\0"
    observer = work/"read.so"
    subprocess.run(["cc","-shared","-fPIC","-O2","-x","c","-","-o",observer,"-ldl"],
                   input=OBSERVER.encode(), check=True)
    env = dict(os.environ, LD_BIND_NOW="1", LD_PRELOAD=str(observer))
    def run(src, first, name):
        expect = [f"first {first}".encode(), b"name ["+name+b"]",
                  b"lookup "+LOADER+(b" 1" if name == LOADER else b" 0"), b"lookup ld-linux-aarch64.so.1 1",
                  b"lookup Z"+(b" 1" if name == b"Z" else b" 0"),
                  b"lookup G"+(b" 1" if name == b"G" else b" 0"), b"Hello world"]
        assert subprocess.check_output([src], env=env).splitlines() == expect
    run(original, 47, LOADER)
    mem_end = load[3] + load[6]
    cases = [("last_file",edge-1), ("first_zero",edge), ("initial_Z",edge-1),
             ("relocated_Z",edge-1), ("new_file_G",edge), ("last_memory",mem_end-1),
             ("page_after_memory",mem_end)]
    for label, va in cases:
        marked = bytearray(data)
        struct.pack_into("<Q", marked, slot+16, va)
        if label in ("initial_Z","relocated_Z"):
            marked[load[2]+load[5]-1] = ord("Z")
        if label == "relocated_Z":
            # The last byte of .data belongs to __dso_handle. Its RELATIVE relocation
            # overwrites the byte unless the high byte of the addend also supplies Z.
            rela = struct.pack("<QQQ", edge-8, 1027, edge-8)
            assert data.count(rela) == 1 and data.index(rela)+23 == 0x4df
            marked[data.index(rela)+23] = ord("Z")
        registered = b"Z" if label == "relocated_Z" else b""
        if label == "new_file_G":
            # Make the original first BSS byte belong to the file instead. The
            # overlapping .comment starts with G and the following byte is zero-filled.
            assert marked[load[2]+load[5]] == ord("G")
            struct.pack_into("<Q", marked, load_at+32, load[5]+1)
            registered = b"G"
        first = registered[0] if registered else 0
        src = work/"source"
        src.write_bytes(marked)
        src.chmod(0o755)
        run(src, first, registered)
        for tool in tools:
            out = work/"output"
            out.write_bytes(b"sentinel")
            out.chmod(0o755)
            result = subprocess.run([tool,"--print-rpath","--set-rpath",REQUEST,"--output",out,src],capture_output=True)
            assert result.stdout == b"\n"
            if result.returncode:
                assert result.returncode == 1 and out.read_bytes() == b"sentinel"
            else:
                assert subprocess.check_output([tool,"--print-rpath",out]) == REQUEST+b"\n"
                run(out, first, registered)
            print(label, hex(va), tool, result.returncode, hashlib.sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    original, *executables = map(Path, sys.argv[1:])
    assert executables
    with TemporaryDirectory(prefix="elf-registered-zero-") as tmp:
        check(original.resolve(), [p.resolve() for p in executables], Path(tmp))
