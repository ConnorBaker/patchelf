"""A tight table admits a changed FLAGS_1 value, while growing its live row set needs room."""
from pathlib import Path
import os
import struct
import subprocess
import tempfile

def run(argv, **kwargs):
    return subprocess.run(argv, capture_output=True, **kwargs)

def check(editor, directory, flag_check=None, debug_check=None, reference=None):
    root = Path(directory)
    folder = root/'private'
    folder.mkdir()
    def so(file, body, *opts):
        r = run(['cc','-fuse-ld=bfd','-shared','-nostdlib','-fPIC','-x','c','-','-x','none',*opts,'-o',file],input=body.encode())
        assert not r.returncode,r.stderr
    so(folder/'libz.so.1', 'const char *zlibVersion(void){return "private";}', '-Wl,-soname,libz.so.1')
    guest = root/'guest'
    code = b'#include <stdio.h>\n#include <dlfcn.h>\nint main(int n,char**v){void*h=dlopen(v[1],RTLD_NOW);if(!h){puts(dlerror());return 1;}const char*(*f)(void)=dlsym(h,"answer");if(!f)return 2;puts(f());}'
    assert not run(['cc','-x','c','-','-ldl','-o',guest],input=code).returncode
    def provider(path,private=False):
        env = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}
        if private: env['LD_LIBRARY_PATH'] = str(folder)
        return run([guest,path],env=env)
    def rows(path):
        b = path.read_bytes()
        sh = struct.unpack_from('<Q', b, 40)[0]
        count = struct.unpack_from('<H', b, 60)[0]
        s = next(s for i in range(count) if (s:=struct.unpack_from('<II4QII2Q',b,sh+64*i))[1]==6)
        table = list(struct.iter_unpack('<QQ', b[s[4]:s[4]+s[5]]))
        stop = next(i for i,(t,v) in enumerate(table) if not t)
        return table, stop, s[4]
    for spare in (0,4):
        source = root/f'libguest-{spare}.so'
        so(source,'extern const char *zlibVersion(void);const char *answer(void){return zlibVersion();}',
           f'-Wl,-z,now,--spare-dynamic-tags={spare}', '-L'+str(folder), '-l:libz.so.1')
        table,stop,pos = rows(source)
        assert len(table)-stop-1==spare
        b = bytearray(source.read_bytes())
        struct.pack_into('<Q',b,pos+16*stop+8,133)
        source.write_bytes(b); table,stop,pos = rows(source)
        assert provider(source).stdout.startswith(b'1.') and provider(source,True).stdout==b'private\n'
        if flag_check:
            probe = run([*flag_check,source],text=True)
            assert probe.returncode == 0 and 'Except.ok' in probe.stdout and '1→2049' in probe.stdout, (probe.stdout,probe.stderr)
        if debug_check:
            probe = run([*debug_check,source],text=True)
            assert probe.returncode == 0 and ('offer=yes setter=true' in probe.stdout if spare else 'setter=false' in probe.stdout), (probe.stdout,probe.stderr)
            if spare:
                assert rows(Path(str(source)+'.out'))[0][:stop+2] == [(21,0)]+table[:stop+1]
        expected = [(t,v|2048 if t==0x6ffffffb else v) for t,v in table]
        assert expected!=table and expected[stop]==(0,133)
        for flags in ([],['--no-clobber-old-sections']):
            out = root/'flag.so'
            q = run([editor,*flags,'--print-needed','--no-default-lib','--output',out,source])
            assert q.returncode==0 and q.stdout==b'libz.so.1\n' and rows(out)[0]==expected
            assert provider(out).returncode==1 and b'libz.so.1' in provider(out).stdout and provider(out,True).stdout==b'private\n'
            print('spare',spare,'keep',bool(flags),'original stop',(0,133),'flags',[(v,expected[i][1]) for i,(t,v) in enumerate(table) if t==0x6ffffffb],'default refused; explicit private')
        out = root/'debug.so'
        out.write_bytes(b'sentinel')
        q = run([editor,'--add-debug-tag','--output',out,source])
        if spare:
            assert q.returncode==0 and rows(out)[0][:stop+2]==[(21,0)]+table[:stop+1]
            assert provider(out).stdout.startswith(b'1.')
        else:
            assert q.returncode and out.read_bytes()==b'sentinel'
        print('spare',spare,'public first DEBUG',q.returncode)
        if reference is not None:
            for keep in ([],['--no-clobber-old-sections']):
                ref = root/'reference.so'
                saved = run([reference,*keep,'--print-needed','--no-default-lib','--output',ref,source])
                assert saved.returncode==0 and saved.stdout==b'libz.so.1\n'
                assert rows(ref)[0]==expected and provider(ref).returncode==1 and provider(ref,True).stdout==b'private\n'
            ref = root/'reference-debug.so'
            q = run([reference,'--add-debug-tag','--output',ref,source])
            assert q.returncode==0 and provider(ref).stdout.startswith(b'1.')
            changed,terminal,offset = rows(ref)
            assert [t for t,_ in changed[:terminal+1]] == [21]+[t for t,_ in table[:stop+1]]
            assert changed[terminal] == (0,133)
            print('reference spare',spare,'DEBUG success; table moved',pos!=offset,'zlib provider works')


if __name__=='__main__':
    import sys
    with tempfile.TemporaryDirectory() as d: check(Path(sys.argv[1]).resolve(),d)
