"""Read an original rounded LOAD page when the active table acquires a second section."""
import os
import struct
import subprocess as sp


def check(work, original, split, selected, broader):
    old, made = original.read_bytes(), split.read_bytes()
    table = lambda b: struct.unpack_from('<Q', b, 40)[0]
    stride, count = struct.unpack_from('<HH', made, 58)
    before, pos = table(old), table(made)
    assert len(old) == len(made) == before+(count-1)*stride
    rows = made[pos:pos+count*stride]
    site = pos+stride
    assert old[pos:pos+len(rows)+8] == bytes(len(rows)+8)
    assert rows[stride] and not rows[stride+1]
    # Original nominal extent ends before this file-backed RX page byte.
    phoff, = struct.unpack_from('<Q',old,32)
    size, n = struct.unpack_from('<HH',old,54)
    loads = [struct.unpack_from('<IIQQQQQQ',old,phoff+i*size) for i in range(n)]
    rx, = [p for p in loads if p[:2] == (1,5)]
    assert rx[2] == rx[3] == 0 and rx[5] == rx[6] < site < (rx[5]+4095)//4096*4096

    source = b"""
#define _GNU_SOURCE
#include <link.h>
#include <stdlib.h>
static int read_site(struct dl_phdr_info *image, size_t n, void *unused) {
    if (*image->dlpi_name) return 0;
    const volatile unsigned char *p = (void *)(image->dlpi_addr + SITE);
    if (p[atoi(getenv("FORMER_BYTE"))] != 0) _Exit(82);
    return 1;
}
__attribute__((constructor)) static void observe(void) { dl_iterate_phdr(read_site,0); }
""".replace(b'SITE',str(site).encode())
    probe = work/'former-directory-byte.so'
    sp.run(['cc','-shared','-fPIC','-x','c','-','-o',probe],input=source,check=True)
    env = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}

    def retained(path, low, provider):
        for i in [0,1]:
            result = sp.run([path],cwd='/',capture_output=True,env=env|{'LD_PRELOAD':str(probe),
                            'LD_BIND_NOW':'1','FORMER_BYTE':str(i)})
            expected = 0 if i or low else 82
            assert result.returncode == expected and (expected or result.stdout == provider), result

    retained(original,True,b'42')
    retained(split,False,b'42')
    for label,place,growth in [('shift',pos+8,0),('end',before,stride)]:
        b = bytearray(made)
        b[pos:pos+len(rows)] = old[pos:pos+len(rows)]
        b[place:place+len(rows)] = rows
        struct.pack_into('<Q',b,40,place)
        out = work/('directory-'+label)
        out.write_bytes(b)
        out.chmod(0o755)
        assert len(b) == len(old)+growth
        retained(out,True,b'42')
        for tool in [selected,broader]:
            edited = work/'directory-next'
            sp.run([tool,'--set-rpath','$ORIGIN/b','--output',edited,out],check=True)
            edited.chmod(0o755)
            retained(edited,True,b'73')
