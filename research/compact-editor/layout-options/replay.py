"""Compare header order, retired storage and diagnostics on a running GNU/Linux package."""
import itertools
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def directory(data):
    word = {1: 4, 2: 8}[data[4]]
    endian = {1: "little", 2: "big"}[data[5]]
    def n(pos, size):
        return int.from_bytes(data[pos:pos+size], endian)
    p, s = n(24+word, word), n(24+2*word, word)
    i = 30+3*word
    ps, pn, ss, sn, ni = (n(i+2*j, 2) for j in range(5))
    names = n(s+ni*ss+8+2*word, word)
    kinds = [n(p+ps*j, 4) for j in range(pn)]
    sections = [data[names+n(s+j*ss,4):].split(b'\0',1)[0] for j in range(sn)]
    return kinds, sections, p, ps


def main(reference, selected, candidate):
    env = {k: v for k, v in os.environ.items() if k not in ('PATCHELF_DEBUG','LD_LIBRARY_PATH')}
    cc = env.get('CC','cc')
    with tempfile.TemporaryDirectory() as d:
        w = Path(d)
        src = w/'original.so'
        dst = w/'libanswer.so'
        (w/'lib.c').write_text("int distribution_answer(void) { return 73; }\n")
        subprocess.run([cc,'-shared','-fPIC','-g','lib.c','-Wl,-rpath,/first',
                        '-Wl,-soname,libanswer.so','-Wl,--hash-style=both','-o',src], cwd=w,check=True)
        shutil.copy(src,dst)
        (w/'client.c').write_text('''#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>
extern int distribution_answer(void);
static int headers(struct dl_phdr_info *i, size_t size, void *arg) {
    if (strstr(i->dlpi_name, "libanswer.so"))
        for (int j=0; j<i->dlpi_phnum; ++j) printf(" %u", i->dlpi_phdr[j].p_type);
    return 0;
}
int main(void) {printf("%d", distribution_answer()); dl_iterate_phdr(headers, 0); puts("");}
''')
        subprocess.run([cc,'client.c','-L.','-lanswer','-Wl,-rpath,$ORIGIN','-o','ask'],cwd=w,check=True)
        def run(*args, e=env):
            return subprocess.run(args,env=e,capture_output=True)
        def guest(data):
            rows = [int(x) for x in run(w/'ask').stdout.split()]
            assert rows == [73]+directory(data)[0], rows
        plain = src.read_bytes()
        h0, s0, p, stride = directory(plain)
        guest(plain)
        # Both independent orders are valid package inputs; keep the LOAD order.
        j, k = h0.index(4), h0.index(0x6474e551)  # PT_NOTE, PT_GNU_STACK
        shuffled = bytearray(plain)
        a, b = slice(p+j*stride,p+(j+1)*stride), slice(p+k*stride,p+(k+1)*stride)
        shuffled[a], shuffled[b] = plain[b], plain[a]
        sort, keep, debug = '--no-sort','--no-clobber-old-sections','--debug'
        long = '/new/'+ 'r'*10000
        for data in (plain,bytes(shuffled)):
            src.write_bytes(data)
            shutil.copy(src,dst)
            guest(data)
            h, names, _, _ = directory(data)
            orig_symbol = data.index(b'distribution_answer\0')
            def edit(tool, flags, path=long, e=env):
                dst.unlink(missing_ok=True)
                r = run(tool,*flags,'--print-rpath','--set-rpath',path,'--output',dst,src,e=e)
                assert (r.returncode,r.stdout)==(0,b'/first\n'), (flags,r.stderr)
                out = dst.read_bytes()
                assert run(tool,'--print-rpath',dst).stdout == path.encode()+b'\n'
                assert src.read_bytes() == data
                guest(out)
                return out,r.stderr
            refs = {}
            for flags in itertools.chain.from_iterable(itertools.combinations((sort,keep,debug),n) for n in range(4)):
                out, err = edit(reference,flags)
                kinds, ns, _, _ = directory(out)
                assert bool(err) == (debug in flags)
                if debug in flags:
                    assert b'writing ' in err and out == refs[tuple(f for f in flags if f!=debug)]
                if sort in flags:
                    assert ns == names and kinds == h+[1]
                else:
                    assert ns != names and kinds != h+[1]
                assert out[orig_symbol:orig_symbol+19]==(b'distribution_answer' if keep in flags else b'Z'*19)
                refs[flags] = out
            for val in ('','0'):
                out, err = edit(reference,(),e=env|{'PATCHELF_DEBUG':val})
                assert err and out == refs[()]
            for flag in (sort,keep,debug):
                dst.write_bytes(b'untouched')
                r = run(selected,flag,'--set-rpath',long,'--output',dst,src)
                assert r.returncode and not r.stdout and dst.read_bytes()==b'untouched'
            for path in ('/new/'+'r'*500,long):
                baseline,_ = edit(selected,(),path)
                for flags in ((),(sort,), (sort,sort)):
                    out,err = edit(candidate,flags,path)
                    assert out==baseline and not err
                    kinds,ns,_,_ = directory(out)
                    assert ns == names and (kinds==h or kinds==h+[1])
                if path==long:
                    assert kinds==h+[1]
                    print('dynstr ordinal',names.index(b'.dynstr'),directory(refs[()])[1].index(b'.dynstr'),
                          ns.index(b'.dynstr'),'; source/flagged LOADs',h.count(1),kinds.count(1))
            for tool in (reference,candidate):
                r = run(tool,sort,'--print-rpath',src)
                assert (r.returncode,r.stdout,r.stderr)==(0,b'/first\n',b'') and src.read_bytes()==data


if __name__ == '__main__':
    main(*(str(Path(a).resolve()) for a in sys.argv[1:]))
