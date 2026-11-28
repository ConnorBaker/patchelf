"""Register published gold executables in a disposable Nix store after ADD then SET."""
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
registrar = runpy.run_path(str(HERE.parents[2]/'production-resolution-cache/residual-nix.py'))['registrar']
ALIAS = r"""
#define _GNU_SOURCE
#include <link.h>
#include <stdlib.h>
#include <unistd.h>
__attribute__((constructor)) static void observe(void) {
    struct link_map *m;
    void *h = dlopen(getenv("CHECK_NAME"),RTLD_NOW|RTLD_NOLOAD);
    int main_image = h && !dlinfo(h,RTLD_DI_LINKMAP,&m) && !*m->l_name;
    if (main_image != atoi(getenv("SHARED_NAME"))) _exit(91);
}
"""


def check(stock,first,second,rows,env,selected,broader,upstream,retired=None):
    with tempfile.TemporaryDirectory(prefix='g.',dir='/tmp') as tmp:
        work = Path(tmp)
        provider = work/'provider'
        provider.mkdir()
        shutil.copyfile(first,provider/first.name)
        key, register = registrar(work/'nix',provider)
        eligible, = (work/'nix/store').glob(key.decode()+'-*')
        old = sp.check_output([broader,'--print-rpath',stock]).rstrip(b'\n')
        pad = len(old)-len(os.fsencode(work))-len(key)-2
        assert pad >= 0
        name = key.decode()+'-'+'x'*pad
        alias = work/name
        alias.symlink_to(eligible)
        raw = stock.read_bytes()
        assert raw.count(old)==1 and len(old)==len(os.fsencode(alias))
        raw = raw.replace(old,os.fsencode(alias))
        arg = '$ORIGIN/'+'r'*197
        for d in [work/arg[8:],work/'release']:
            d.mkdir()
            shutil.copyfile(second,d/first.name)
        observer = work/'probe.so'
        sp.run(['cc','-shared','-fPIC','-x','c','-','-o',observer],input=ALIAS.encode(),check=True)
        registrations = {}
        def observe(file,has_edge,value):
            data = file.read_bytes()
            positions = [i for i in range(len(data)) if data.startswith(key,i)]
            if data not in registrations:
                registrations[data] = register(file), register(file,admit=False)
            assert registrations[data] == (has_edge,False), (file,positions)
            assert bool(positions)==has_edge
            runenv = env | {'LD_PRELOAD':str(observer),'CHECK_NAME':name,'SHARED_NAME':str(int(shared))}
            assert sp.check_output([file],cwd='/',env=runenv)==str(value).encode()
            return positions
        def write(tool,flags,operation,arg,file,label):
            out = work/label
            sp.run([tool,*flags,operation,arg,'--output',out,file],check=True)
            out.chmod(0o755)
            return out

        for shared in [False,True]:
            src = work/'src'
            b = bytearray(raw)
            if shared:
                dyn, = [ph for _,ph in rows(b)[0] if ph[0]==2]
                tags = {}
                for p in range(dyn[2],dyn[2]+dyn[5],16):
                    tag,val = struct.unpack_from('<QQ',b,p)
                    if not tag: break
                    tags[tag]=val
                assert 14 not in tags and b[p:p+32]==bytes(32)
                struct.pack_into('<QQ',b,p,14,tags[29]+len(os.fsencode(work))+1)
            src.write_bytes(b)
            src.chmod(0o755)
            assert len(observe(src,True,42))==1
            tools = [('selected',selected,[]),('broader',broader,[]),('upstream',upstream,[]),
                     ('upstream-keep',upstream,['--no-clobber-old-sections'])]
            if retired is not None:
                tools.append(('retired',retired,[]))
            for a,tool,flags in tools:
                added = write(tool,flags,'--add-rpath',arg,src,'add-'+a)
                assert sp.check_output([tool,'--print-rpath',added]).strip()==os.fsencode(alias)+b':'+arg.encode()
                add_offsets = observe(added,True,42)
                alias.unlink()
                observe(added,True,73)
                alias.symlink_to(eligible)
                setters = [('selected',selected,[]),('broader',broader,[]),('upstream',upstream,[])] if tool!=upstream else [
                    ('upstream',upstream,[]),('upstream-keep',upstream,['--no-clobber-old-sections'])]
                if retired is not None:
                    setters.append(('retired',retired,[]))
                for s,setter,more in setters:
                    out = write(setter,more,'--set-rpath','$ORIGIN/release',added,'final')
                    assert sp.check_output([setter,'--print-rpath',out])==b'$ORIGIN/release\n'
                    assert key not in sp.check_output([setter,'--print-needed',out])
                    if shared: assert sp.check_output([setter,'--print-soname',out]).strip()==name.encode()
                    has_edge = shared or a=='selected'
                    offsets = observe(out,has_edge,73)
                    print('SONAME' if shared else 'private',a,s,add_offsets,offsets,'registered',has_edge)
