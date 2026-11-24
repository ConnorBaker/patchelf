"""Observe cache election and old section reads in first SONAME and RUNPATH edits."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,os,struct,subprocess as sp
ref,base,cand=map(lambda s:Path(s).resolve(),sys.argv[1:])
def run(*a,ok=True,lib=None):
    env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD']}
    if lib:env['LD_LIBRARY_PATH']=str(lib)
    return sp.run(a,text=True,capture_output=True,check=ok,env=env)
def tables(p):
    b=p.read_bytes();st=struct.unpack_from('<Q',b,40)[0];n,shstr=struct.unpack_from('<HH',b,60);ss=[struct.unpack_from('<II4Q2I2Q',b,st+64*i) for i in range(n)]
    names=ss[shstr][4];by={b[names+s[0]:b.index(0,names+s[0])]:s for s in ss}
    ph=struct.unpack_from('<Q',b,32)[0];pn=struct.unpack_from('<H',b,56)[0];ps=[struct.unpack_from('<II6Q',b,ph+56*i) for i in range(pn)]
    return b,by,ps
def present(p):
    b,ss,ps=tables(p);active=[]
    for ph in ps:
        if ph[0]!=4:continue
        start,end=ph[2],ph[2]+ph[5]
        while start+12<=end:
            ns,ds,k=struct.unpack_from('<III',b,start);name=b[start+12:start+12+ns];pos=(start+12+ns+3)&~3
            if pos+ds>end:break
            if name==b'NixOS\0' and k==0x63a86cb6:active.append(b[pos:pos+ds])
            start=(pos+ds+3)&~3
    return b'.note.nixos.ldcache' in ss,active
with TemporaryDirectory(prefix='patchelf-first-cache-') as tmp:
    w=Path(tmp);old=w/'old';new=w/'new';old.mkdir();new.mkdir()
    helper='libpath-answer.so';alternate='libother-answer.so';product=w/'client.c'
    for folder,lib,value in [(old,helper,19),(new,helper,67),(old,alternate,83)]:
        c=w/'helper.c';c.write_text(f'int answer(void){{return {value};}}');run('cc','-fPIC','-shared',c,f'-Wl,-soname,{lib}','-o',folder/lib)
    product.write_text('extern int answer(void);int observe(void){return answer();}')
    def load(p,lib):return int(run(sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).observe())',p,lib=lib).stdout)
    f=w/'source.so'
    for origin in ['assembled','assembled-stripped','upstream']:
        cmd=['cc','-fuse-ld=bfd','-shared','-fPIC','-Wl,--build-id=none',product,'-L'+str(old),'-l:'+helper,'-o',f]
        if origin.startswith('assembled'):
            note=w/'cache.S';desc=helper.encode()+b'\0='+os.fsencode(old/helper)+b'\0\0'
            note.write_text('.section .note.nixos.ldcache,"a",%note\n.balign 4\n.long 6,'+str(len(desc))+',0x63a86cb6\n.asciz "NixOS"\n.balign 4\n.byte '+','.join(map(str,desc))+'\n.balign 4\n.section .note.GNU-stack,"",%progbits\n')
            run(*cmd,note)
            if origin.endswith('stripped'):
                stripped=w/'stripped.so';run('strip','-s','-o',stripped,f);stripped.replace(f)
        else:
            run(*cmd,'-Wl,-rpath,'+str(old));run(ref,'--build-resolution-cache',f)
            # Adapt only the old search row, leaving the producer's entire published note intact.
            b,ss,_=tables(f);data=bytearray(b);s=ss[b'.dynamic']
            pos,=[p for p in range(s[4],s[4]+s[5],16) if struct.unpack_from('<Q',b,p)[0]==29]
            struct.pack_into('<QQ',data,pos,24,0);f.write_bytes(data)
        raw,sections,_=tables(f);ds=sections[b'.dynamic'];st=sections[b'.dynstr'];ns=sections[b'.note.nixos.ldcache']
        assert present(f)[0] and len(present(f)[1])==1 and run(ref,'--print-rpath',f).stdout=='\n' and load(f,old)==19
        body=raw[ns[4]:ns[4]+ns[5]]
        for label,tool in [('upstream',ref),('selected',base),('proposal',cand)]:
            for mode,opts,value in [('soname',['--set-soname','libfirst.so.3'],19),('rpath',['--set-rpath','$ORIGIN/new'],67),
                  ('soname+dependency',['--set-soname','libfirst.so.3','--replace-needed',helper,alternate],83)]:
                out=w/'moved.so';out.write_bytes(b'sentinel')
                z=run(tool,'--no-clobber-old-sections',*opts,'--output',out,f,ok=False)
                if z.returncode:
                    print(origin,label,mode,'refused',z.stderr.strip(),flush=True);assert out.read_bytes()==b'sentinel';continue
                b=out.read_bytes();named,active=present(out);fixed=b[ns[4]:ns[4]+ns[5]]
                kept=all(raw[s[4]:s[4]+s[5]]==b[s[4]:s[4]+s[5]] for s in [ds,st])
                call=load(out,None if mode=='rpath' else old)
                print(origin,label,mode,'named/runtime',named,len(active),'old note',('unchanged' if fixed==body else 'zero' if not any(fixed) else 'reused'),'fixed dyn+str',kept,'provider',call,flush=True)
                assert call==value and (named,bool(active))==(mode=='soname',mode=='soname')
                if label=='proposal':assert kept
