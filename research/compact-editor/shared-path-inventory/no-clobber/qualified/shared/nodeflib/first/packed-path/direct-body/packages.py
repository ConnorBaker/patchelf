"""Compare stopped-table construction at the ordinary GNU library entry points."""
import argparse, hashlib, os, struct, subprocess, tempfile
from pathlib import Path

def call(args, **kw):
    return subprocess.run(args, capture_output=True, **kw)

def build(out, body, *opts):
    q=call(['cc','-fuse-ld=bfd','-shared','-nostdlib','-fPIC','-x','c','-','-x','none', *opts, '-o',out],input=body.encode())
    assert q.returncode==0,q.stderr

def data(prog):
    b=prog.read_bytes()
    phoff,shoff=struct.unpack_from('<QQ',b,32)
    ps=[struct.unpack_from('<II6Q',b,phoff+56*i) for i in range(struct.unpack_from('<H',b,56)[0])]
    ss=[struct.unpack_from('<II4QII2Q',b,shoff+64*i) for i in range(struct.unpack_from('<H',b,60)[0])]
    d=next(s for s in ss if s[1]==6)
    pool=ss[d[6]]
    rows=list(struct.iter_unpack('<QQ',b[d[4]:d[4]+d[5]]))
    stop=next(i for i,(t,v) in enumerate(rows) if t==0)
    return b,[(d[4],d[5]),(pool[4],pool[5])],rows,stop,sum(p[0]==1 for p in ps)

def exercise(w,editors,reference):
    w.mkdir(exist_ok=True)
    (w/'private').mkdir();(w/'initial').mkdir()
    for folder,n in [('private',73),('initial',37)]:
        build(w/folder/'libdep.so',f'int provider(void) {{return {n};}}','-Wl,-soname,libdep.so')
    build(w/'initial/libextra.so','int secondary(void) {return 1;}','-Wl,-soname,libextra.so')
    q=call(['cc','-x','c','-','-o',w/'load','-ldl'],input=b'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char**argv){
 void*h=dlopen(argv[1],RTLD_NOW); if(!h){puts(dlerror());return 4;}
 int(*f)(void)=dlsym(h,"observe"); if(!f)return 5;
 printf("%d %d\\n",f(),argc==2||dlopen(argv[2],RTLD_NOW|RTLD_NOLOAD)==h);return 0;
}''');assert not q.returncode,q.stderr
    def loaded(path,*alias, first=None):
        env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
        if first:env['LD_LIBRARY_PATH']=str(w/first)
        return call([w/'load',path,*alias],env=env)
    for slack in (1,5):
        src=w/f'libapp-{slack}.so'
        build(src,'extern int provider(void); int observe(void) {return provider();}',
              '-L'+str(w/'initial'),'-ldep',f'-Wl,--spare-dynamic-tags={slack-1}')
        b,wins,rows,stop,loads=data(src)
        assert slack==len(rows)-stop and loaded(src,first='initial').stdout==b'37 1\n', (slack, len(rows)-stop,loaded(src,first="initial"))
        original=bytearray(b);struct.pack_into('<Q',original,wins[0][0]+16*stop+8,2797)
        if slack==5:struct.pack_into('<2Q',original,wins[0][0]+16*(stop+2),0x6000000f,348)
        src.write_bytes(original)
        for k in (False,True):
            for tag,opt,arg in [('path','--set-rpath','$ORIGIN/private'),('soname','--set-soname','newalias.so'),('needed','--add-needed','libextra.so')]:
                outs=[]
                for label,cmd in editors:
                    dst=w/f'{label}.so'
                    dst.write_bytes(b'untouched')
                    q=call([cmd,*(['--no-clobber-old-sections'] if k else []),'--print-needed',opt,arg,'--output',dst,src])
                    assert q.stdout==b'libdep.so\n' and src.read_bytes()==original,(tag,q)
                    if q.returncode:
                        assert dst.read_bytes()==b'untouched' and k and tag=='needed',(label,tag,q.stderr)
                        outs.append(None); continue
                    after,ws,dr,ds,count=data(dst);assert dr[ds]==(0,2797)
                    if k:assert all(original[a:a+l]==after[a:a+l] for a,l in wins)
                    if tag=='path':
                        assert loaded(dst).stdout==b'73 1\n'
                        miss=w/'private/withheld'
                        (w/'private/libdep.so').rename(miss)
                        try:assert loaded(dst).returncode==4 and loaded(dst,first='initial').stdout==b'37 1\n'
                        finally:miss.rename(w/'private/libdep.so')
                    if tag=='soname':assert loaded(dst,arg,first='initial').stdout==b'37 1\n'
                    if tag=='needed':
                        assert loaded(dst,first='initial').stdout==b'37 1\n'
                        x=w/'initial/libextra.so';x.rename(w/'initial/withheld')
                        try:assert loaded(dst,first='initial').returncode==4
                        finally:(w/'initial/withheld').rename(x)
                    outs.append((after,count-loads,ws))
                assert outs[0]==outs[1],(tag,slack,k, [(len(o[0]),o[1],o[2]) if o else None for o in outs])
                print(slack,k,tag, ('refuse' if not outs[0] else (len(outs[0][0]),outs[0][1],*outs[0][2])),flush=True)
    # A future source reader does observe storage following the original NULL.
    for label,cmd in [*editors,('upstream',reference)]:
        src=w/'libapp-5.so'
        b,wins,rows,stop,_=data(src)
        path='$ORIGIN/private'
        newer='$ORIGIN/initial'
        assert len(path)==len(newer)
        for dormant in (False,True):
            before=bytearray(b)
            struct.pack_into('<QQ',before,wins[0][0]+16*(stop+2),1 if dormant else 0,wins[1][1]+1)
            inp=w/'sibling.so';inp.write_bytes(before)
            mid=w/'elected.so';end=w/'moved.so'
            f=['--no-clobber-old-sections','--set-rpath']
            q=call([cmd,*f,path,'--output',mid,inp])
            assert not q.returncode,q.stderr
            assert loaded(mid).stdout==b'73 1\n'
            mb,mw,mrows,mstop,_=data(mid)
            idx=next(v for t,v in mrows[:mstop] if t==29)
            assert idx==wins[1][1] and mrows[mstop+1]==(1 if dormant else 0,idx+1)
            q=call([cmd,*f,newer,'--output',end,mid])
            assert not q.returncode,q.stderr
            assert loaded(end).stdout==b'37 1\n'
            after,aw,arows,astop,_=data(end)
            finalIndex=next(v for t,v in arows[:astop] if t==29)
            slot=after[mw[1][0]+idx:mw[1][0]+idx+len(path)+1]
            assert slot==(path if dormant else newer).encode()+b'\x00'
            assert finalIndex==(idx+len(path)+1 if dormant else idx)
            print(label,'dormant',dormant, 'old/new index',idx,finalIndex,
                  'retired bytes',slot,'provides',73,37,flush=True)
        (w/f'{label}-mid.so').write_bytes(mid.read_bytes())
        (w/f'{label}-end.so').write_bytes(end.read_bytes())
    oldpath=w
    w=w.with_name('relocated')
    oldpath.rename(w)
    for label,_ in [*editors,('upstream',reference)]:
        assert loaded(w/f'{label}-end.so').stdout==b'37 1\n'
        assert loaded(w/f'{label}-mid.so').stdout==b'73 1\n'
    for k in (False,True):
        src=w/'libapp-1.so';out=w/'upstream-needed.so'
        flags=['--no-clobber-old-sections'] if k else []
        q=call([reference,*flags,'--add-needed','libextra.so','--output',out,src])
        assert not q.returncode and loaded(out,first='initial').stdout==b'37 1\n',q
        print('upstream','packed NEEDED',k,'provides 37')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('staged',type=Path);p.add_argument('direct',type=Path);p.add_argument('upstream',type=Path);options=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-stopped-table-') as tmp:
        exercise(Path(tmp)/'original', [('staged',options.staged.resolve()),('direct',options.direct.resolve())],options.upstream.resolve())
