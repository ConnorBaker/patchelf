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


def directory(data, rows):
    programs, _ = rows(data)
    dyn, = (p for _,p in programs if p[0]==2)
    tags = {}
    for stop in range(dyn[2],dyn[2]+dyn[5],16):
        tag, value = struct.unpack_from('<QQ',data,stop)
        if not tag: break
        tags[tag] = stop+8,value
    va = tags[5][1]
    base, = {p[2]+va-p[3] for _,p in programs if p[0]==1 and p[3]<=va<p[3]+p[5]}
    return tags,base,stop


def check(stock,first,second,rows,env,selected,broader,upstream,retired=None,terminal=False):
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
        if terminal:
            terminal_cases(work,raw,alias,eligible,arg,rows,env,selected,broader,key,register)
            return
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
                tags,_,stop = directory(b,rows)
                assert 14 not in tags and b[stop:stop+32]==bytes(32)
                struct.pack_into('<QQ',b,stop,14,tags[29][1]+len(os.fsencode(work))+1)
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


def terminal_cases(work,raw,alias,eligible,arg,rows,env,selected,broader,key,register):
    old = os.fsencode(alias)
    requested = old+b':'+arg.encode()
    release = b'$ORIGIN/release'
    probe = work/'soname.so'
    sp.run(['cc','-shared','-fPIC','-x','c','-','-o',probe,'-ldl'],check=True,input=b'''
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
static int opens_main(const char *name, struct link_map *main_map) {
    struct link_map *found;
    void *handle=dlopen(name,RTLD_NOW|RTLD_NOLOAD);
    return handle && !dlinfo(handle,RTLD_DI_LINKMAP,&found) && found==main_map;
}
__attribute__((constructor)) static void observe(void) {
    struct link_map *m;
    if (dlinfo(dlopen(NULL,RTLD_NOW),RTLD_DI_LINKMAP,&m)) _exit(90);
    const char *strings = NULL;
    long soname = -1, runpath = -1;
    for (const ElfW(Dyn) *r=m->l_ld; r->d_tag; r++) {
        if(r->d_tag==DT_STRTAB) strings=(const char *)r->d_un.d_ptr;
        if(r->d_tag==DT_SONAME) soname=r->d_un.d_val;
        if(r->d_tag==DT_RUNPATH) runpath=r->d_un.d_val;
    }
    if(!strings || runpath<0) _exit(91);
    if(!opens_main("",m) || opens_main(getenv("QUERY_NAME"),m)!=atoi(getenv("EXPECT_MAIN"))) _exit(93);
    fprintf(stderr,"%ld %ld %s\\n",runpath,soname,soname<0?"":strings+soname);
    const char *p=getenv("PIN_SONAME_INDEX");
    if(p && soname!=atol(p)) _exit(92);
}
''')
    def save(name,data):
        out = work/name
        out.write_bytes(data)
        out.chmod(0o755)
        return out
    def edit(tool,src,op,request,previous):
        dst = work/'command-out'
        for flags in ([],['--print-rpath']):
            r = sp.run([tool,*flags,op,request,'--output',dst,src],capture_output=True,check=True)
            assert r.stdout==(previous+b'\n' if flags else b'')
            if flags: assert dst.read_bytes()==quiet
            else: quiet=dst.read_bytes()
        return quiet
    def readings(file,path,soname,value,n_hash,pin=None):
        b = file.read_bytes()
        tags,base,_ = directory(b,rows)
        def spelling(pos): return b[pos:b.index(0,pos)]
        ix = tags.get(14,(None,-1))[1]
        assert (spelling(base+ix) if ix>=0 else None)==soname
        assert spelling(base+tags[29][1])==path
        assert sp.check_output([selected,'--print-rpath',file])==path+b'\n'
        cmd = [file]
        for settings in ({},{'LD_BIND_NOW':'1'}):
            query=':'+arg
            environment = env|settings|{'LD_PRELOAD':str(probe),'QUERY_NAME':query,
                                        'EXPECT_MAIN':str(int(soname==query.encode()))}
            r = sp.run(cmd,cwd='/',env=environment,capture_output=True,check=True)
            assert r.stdout==str(value).encode()
            assert r.stderr.splitlines()==[f'{tags[29][1]} {ix} '.encode()+(soname or b'')]
            if pin is not None:
                some = sp.run(cmd,cwd='/',env=environment|{'PIN_SONAME_INDEX':str(pin)},capture_output=True)
                assert some.returncode==(0 if pin==ix else 92)
        assert b.count(key)==n_hash
        assert (register(file),register(file,admit=False))==(bool(n_hash),False)

    for marked in (False,True):
        src = bytearray(raw)
        orig,oldbase,stop = directory(src,rows)
        index = orig[29][1]
        old_end = index+len(old)
        if marked:
            assert 14 not in orig and src[stop:stop+32]==bytes(32)
            struct.pack_into('<QQ',src,stop,14,old_end)
        original = save('source',src)
        readings(original,old,b'' if marked else None,42,1,old_end if marked else None)
        added = edit(broader,original,'--add-rpath',arg,old)
        tags,base,_ = directory(added,rows)
        assert base!=oldbase and added[base]==0
        assert key not in added[oldbase+index:oldbase+old_end]
        assert tags[29][1]!=index and index+len(requested)<tags[10][1]
        if marked:
            assert tags[14][1]==old_end and tags[29][1]==old_end+1
            print('ordinary SONAME/path indices',old_end,old_end+1)
            native = save('ordinary-add',added)
            readings(native,requested,b'',42,1,old_end)
            replacement = save('ordinary-set',edit(selected,native,'--set-rpath',release,requested))
            after,_,_ = directory(replacement.read_bytes(),rows)
            assert (after[14][1],after[29][1])==(old_end,old_end+1)
            readings(replacement,release,b'',73,0,old_end)
        names = ('corrupt-name','resident-empty') if marked else ('terminal','detached-copy')
        for label in names:
            b=bytearray(added)
            b[base+index:base+index+len(requested)+1]=requested+b'\0'
            struct.pack_into('<Q',b,tags[29][0],index)
            if label=='resident-empty': struct.pack_into('<Q',b,tags[14][0],0)
            if label=='detached-copy': b[oldbase+index:oldbase+old_end]=old
            file=save(label,b)
            name=(b':'+arg.encode() if label=='corrupt-name' else b'') if marked else None
            detached=int(label=='detached-copy')
            readings(file,requested,name,42,1+detached,old_end if marked else None)
            alias.unlink()
            assert sp.check_output([file],cwd='/',env=env)==b'73'
            alias.symlink_to(eligible)
            final=save('following-set',edit(selected,file,'--set-rpath',release,requested))
            readings(final,release,name,73,detached)
            provider, = (work/'release').iterdir()
            missing=work/'withdrawn'
            provider.rename(missing)
            failed=sp.run([final],cwd='/',env=env,capture_output=True)
            assert failed.returncode==127 and os.fsencode(provider.name) in failed.stderr
            missing.rename(provider)
            print(label,'SONAME',name,'registered after SET',bool(detached))
