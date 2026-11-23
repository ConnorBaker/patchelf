"""Observe explicit layout quanta on a GNU package that needs a new string-pool LOAD."""
import shutil
import struct
import subprocess

from program_headers import GUEST, headers


MAP = r"""
#include <stdio.h>
#include <sys/stat.h>
static int phdr_file_page(void) {
    FILE *maps = fopen("/proc/self/maps", "r");
    int fd = open("/proc/self/exe", O_RDONLY);
    ElfW(Ehdr) h;
    struct stat st;
    if (!maps || fd < 0 || fstat(fd, &st) || read(fd, &h, sizeof h) != sizeof h) return 0;
    unsigned long at = getauxval(AT_PHDR), lo, hi, off, ino;
    char line[8192], perms[5];
    while (fgets(line, sizeof line, maps)) {
        if (sscanf(line, "%lx-%lx %4s %lx %*s %lu", &lo, &hi, perms, &off, &ino) == 5 && lo <= at && at < hi)
            return perms[0] == 'r' && ino == st.st_ino && off + (at-lo) == h.e_phoff;
    }
    return 0;
}
"""


def check(reference, compact, work, run, readelf, dynamic, old, new):
    root = work / 'page-size'
    lib = root/'lib'
    bindir = root/'bin'
    lib.mkdir(parents=True)
    bindir.mkdir()
    for donor, name in [('old', old), ('new', new)]:
        shutil.copyfile(work/donor/name, lib/name)
    path = '$ORIGIN/../lib' + ':/unused' * 8300
    src = bindir/'original'
    body = GUEST.replace('int main(void) {', MAP+'\nint main(void) { if (!phdr_file_page()) return 103;')
    run(['cc','-fuse-ld=bfd','-fPIE','-pie','-x','c','-','-x','none',
         '-Wl,-z,max-page-size=4096', f'-L{lib}', '-lfirst', f'-Wl,--enable-new-dtags,-rpath,{path}', '-o', src], data=body)
    def start(file):
        return subprocess.run([file], env={'LC_ALL':'C'}, cwd=work, capture_output=True)
    assert start(src).returncode == 17
    base = src.read_bytes()
    assert len(dynamic(base)[0]) > 65536 and new.encode()+b'\0' not in dynamic(base)[0]
    needed = [new if s == old else s for s in readelf(src)[0]]
    before = [p for p in headers(src)[1] if p[0] == 1]
    for label, editor in [('upstream', reference), ('compact', compact)]:
        # A page option supplies no extra work when the command only reads the file.
        identity = bindir/(label+'-identity')
        for value in ['3', '8192', '65536', '\v +8192trailing', '4294975488']:
            result = run([editor,'--page-size',value,'--print-needed','--output',identity,src])
            assert identity.read_bytes() == base and result.stdout.splitlines() == readelf(src)[0]
        for args in [['--page-size','0','--page-size','8192',src], ['--page-size','@8192',src], [src,'--page-size']]:
            identity.write_bytes(b'prior output')
            err = run([editor,'--print-needed','--output',identity,*args], ok=False)
            assert err.returncode and not err.stdout and err.stderr and identity.read_bytes() == b'prior output'
        run([editor,'--page-size','3','--set-os-abi','Linux','--output',identity,src])
        assert identity.read_bytes() == base[:7]+b'\x03'+base[8:]
        layouts = []
        for page in [8192, 65536]:
            out = bindir/f'{label}-{page}'
            run([editor,'--page-size',str(page),'--replace-needed',old,new,'--output',out,src])
            assert readelf(out)[:2] == (needed, [path])
            assert run([editor, '--print-needed',out]).stdout.splitlines() == needed
            assert run([editor, '--print-rpath',out]).stdout == path+'\n'
            loaded = start(out)
            assert (loaded.returncode,loaded.stderr) == (29,b''), loaded
            loads = [p for p in headers(out)[1] if p[0] == 1]
            added = [p for p in loads if p not in before and p[7] == page and p[2]%page == p[3]%page]
            data = out.read_bytes()
            pool, words, section = dynamic(data)
            va, off, n = struct.unpack_from('<QQQ',data,section+16)
            assert [struct.unpack_from('<Q',data,words[t][0])[0] for t in (5,10)] == [va,n]
            assert n == len(pool) and any(p[2]<=off and off+n<=p[2]+p[5] and p[3]+off-p[2]==va for p in added)
            layouts.append((off,va))
        assert layouts[0] != layouts[1]
    (lib/new).unlink()
    for out in bindir.glob('*-*'):
        if out.name.endswith('identity'):
            continue
        missing = start(out)
        assert missing.returncode and new.encode() in missing.stderr, missing
