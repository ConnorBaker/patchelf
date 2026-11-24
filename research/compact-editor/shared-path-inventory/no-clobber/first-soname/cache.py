"""Compare first SONAME and periodic cache builds using named and live PT_NOTE readings."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from cases import dynamic, enroll, inputs, sections
from resolution_note import MAIN


def build(src):
    # The original package omits GNU build-id. Supply a GNU NOTE for the cache writer.
    first = path = interp = index = 0
    for _ in range(4):
        subprocess.run(['cc','-fuse-ld=bfd','-O2','-fPIC','-shared','-Wl,--build-id=sha1',
                        '-Wl,-rpath,/old/search','-DREGISTER_IN_ELF','-DCHECK_FIRST_NEEDED',
                        f'-DNEEDED_INDEX={index}',f'-DSONAME_OFFSET={first}',f'-DPATH_OFFSET={path}',
                        f'-DINTERP_OFFSET={interp}',inputs.HERE/'package.c','-ldl','-o',src],check=True)
        enroll(src,'first')
        b = src.read_bytes()
        table, rows = dynamic(b)
        pool, size, new_interp = inputs.origins(src)
        new = table[4], b.index(inputs.PATH,pool,pool+size), new_interp, rows[0][1]
        if new == (first,path,interp,index):
            return
        first,path,interp,index = new
    raise AssertionError('original offsets did not stabilize')


def monitor(work):
    pre, _ = MAIN.split('int main(void) {')
    pre = pre.replace('if (o->dlpi_name[0]) return 0;', 'if (strcmp(o->dlpi_name,(const char *)arg)) return 0;')
    code = pre + """
int main(int argc,char **argv) {
    void *h = dlopen(argv[1],RTLD_NOW);
    if (!h) return 1;
    int (*test)(void) = dlsym(h,"package_status");
    if (!test) return 2;
    dl_iterate_phdr(notes,argv[1]);
    printf("package %d\\n",test());
}
"""
    exe = work/'monitor'
    subprocess.run(['cc','-x','c','-','-ldl','-o',exe],input=code,text=True,check=True)
    return exe


def read_notes(probe,src):
    b=src.read_bytes()
    _,_,ss=sections(b)
    names=ss[struct.unpack_from('<H',b,62)[0]][4]
    rows=[r for r in ss if b.startswith(b'.note.nixos.ldcache\0',names+r[0])]
    observed=subprocess.check_output([probe,src],text=True).splitlines()
    if rows:
        only, = rows
        raw=b[only[4]:only[4]+only[5]]
        owner,size,typ = struct.unpack_from('<III',raw)
        assert owner==6 and typ==0x63a86cb6 and raw[12:18]==b'NixOS\0'
        desc=raw[20:20+size]
        leaves=desc[:-1].split(b'\0')
        assert desc.endswith(b'\0\0') and b'libc.so.6' in leaves
        assert observed[:-1]==['cache '+desc.hex()]
    else:
        desc=None
        assert observed[:-1]==[]
    return desc,int(observed[-1].split()[1])


def work(d,old,new,cpp):
    source=d/'original.so'
    build(source)
    probe=monitor(d)
    assert read_notes(probe,source)==(None,1)
    build_cache=['--build-resolution-cache']
    soname=['--set-soname','/old/search']
    tools = [('old',old),('new',new),('C++',cpp)]
    cached = {}
    for label,tool in tools:
        cache=d/(label+'-cached.so')
        res=subprocess.run([tool,*build_cache,'--output',cache,source],capture_output=True)
        assert res.returncode==0, res.stderr
        desc,status=read_notes(probe,cache)
        assert desc and status==1,(label,desc,status)
        cached[label]=cache
    assert cached['new'].read_bytes()==cached['old'].read_bytes()
    assert read_notes(probe,cached['new'])==read_notes(probe,cached['C++'])
    # Re-elect the copied build-id section in this one-note GNU input.
    repaired = d/'section-matches-segment.so'
    b = bytearray(cached['old'].read_bytes())
    sh,sw,ss = sections(b)
    names = ss[struct.unpack_from('<H',b,62)[0]][4]
    ix, = [i for i,r in enumerate(ss) if b.startswith(b'.note.gnu.build-id\0',names+r[0])]
    note = ss[ix]
    ppos, = struct.unpack_from('<Q',b,32)
    pw,pn = struct.unpack_from('<HH',b,54)
    ph, = [row for i in range(pn) if (row:=struct.unpack_from('<II6Q',b,ppos+i*pw))[0]==4]
    assert note[4] != ph[2] and b[note[4]:note[4]+note[5]] == b[ph[2]:ph[2]+note[5]]
    assert not any(r[1]==7 and r[4]==ph[2] for r in ss)
    print('build-id sh_offset',note[4],'selected PT_NOTE file beginning',ph[2],'note length',note[5])
    struct.pack_into('<QQ',b,sh+ix*sw+16,ph[3],ph[2])
    repaired.write_bytes(b)
    assert read_notes(probe,repaired)==(desc,1)
    for flag,expected_status in [([],0),(['--no-clobber-old-sections'],1)]:
        out = d/'checked.so'
        subprocess.run([cpp,*flag,*soname,'--output',out,repaired],check=True)
        assert read_notes(probe,out)==(desc,expected_status)
        assert subprocess.check_output([cpp,'--print-soname',out])==b'/old/search\n'
        print('source with matching build-id section, C++ SET',flag,'package',expected_status)
    for label,tool in tools:
        for origin in [source,cached['old'],cached['C++']]:
            combined=None
            for name,ops in [('set',soname),('set-build',soname+build_cache),('build-set',build_cache+soname)]:
                out=d/'published.so'
                out.write_bytes(b'sentinel')
                r=subprocess.run([tool,*ops,'--output',out,origin],capture_output=True)
                if r.returncode:
                    if label=='C++' and origin==cached['old']:
                        assert b'non-contiguous SHT_NOTE sections' in r.stderr
                    else:
                        assert label=='old' and b'retained reader' in r.stderr, (label,r)
                    assert out.read_bytes()==b'sentinel'
                    print(label,origin.stem,name,'refused',r.stderr.decode().strip())
                    continue
                assert label!='old'
                expected=desc if (origin!=source or name!='set') else None
                actual,status=read_notes(probe,out)
                assert status==(label=='new') and actual==expected, (label,origin.name,name,status,actual,expected)
                assert subprocess.check_output([tool,'--print-soname',out])==b'/old/search\n'
                assert subprocess.check_output([tool,'--print-needed',out])==subprocess.check_output([tool,'--print-needed',origin])
                print(label,origin.stem,name,'cache',repr(actual),'package',status)
                if name=='set-build': combined=out.read_bytes()
                if name=='build-set': assert combined==out.read_bytes()


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        work(Path(tmp),*(Path(p).resolve() for p in sys.argv[1:]))
