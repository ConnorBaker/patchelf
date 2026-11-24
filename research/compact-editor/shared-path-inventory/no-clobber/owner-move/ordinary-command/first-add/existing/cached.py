"""Read original and final named, mapped and fixed-offset cache observations on existing path edits."""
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
with TemporaryDirectory(prefix='patchelf-present-cache-') as tmp:
    w=Path(tmp);old=w/'old';new=w/'new';old.mkdir();new.mkdir();helper='libpresentcache.so'
    for folder,v in [(old,19),(new,67)]:
        c=w/'helper.c';c.write_text(f'int answer(void){{return {v};}}');run('cc','-fPIC','-shared',c,f'-Wl,-soname,{helper}','-o',folder/helper)
    product=w/'client.c';product.write_text('extern int answer(void);int observe(void){return answer();}')
    def load(p,lib=None):return int(run(sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).observe())',p,lib=lib).stdout)
    f=w/'source.so';path=str(old);operand=str(new)
    for origin in ['assembled','assembled-stripped','upstream']:
        cmd=['cc','-fuse-ld=bfd','-shared','-fPIC','-Wl,--build-id=none',product,'-L'+str(old),'-l:'+helper,'-Wl,-rpath,'+path,'-o',f]
        if origin.startswith('assembled'):
            desc=helper.encode()+b'\0='+os.fsencode(old/helper)+b'\0\0';note=w/'n.S'
            note.write_text('.section .note.nixos.ldcache,"a",%note\n.balign 4\n.long 6,'+str(len(desc))+',0x63a86cb6\n.asciz "NixOS"\n.balign 4\n.byte '+','.join(map(str,desc))+'\n.balign 4\n.section .note.GNU-stack,"",%progbits\n')
            run(*cmd,note)
            if origin.endswith('stripped'):run('strip','-s',f)
        else:run(*cmd);run(ref,'--build-resolution-cache',f)
        raw,ss,_=tables(f);ns=ss[b'.note.nixos.ldcache'];area=slice(ns[4],ns[4]+ns[5]);active=present(f)
        assert active[0] and len(active[1])==1 and load(f)==19 and load(f,new)==67
        for label,tool in [('upstream',ref),('selected',base),('candidate',cand)]:
            for mode,opts,force,text in [('append',['--add-rpath',operand],False,path+':'+operand),
                    ('set-computed',['--set-rpath',path+':'+operand],False,path+':'+operand),
                    ('force-only',['--force-rpath','--set-rpath',path],True,path),
                    ('unchanged',['--set-rpath',path],False,path)]:
                out=w/'out.so';out.write_bytes(b'sentinel')
                z=run(tool,'--no-clobber-old-sections','--print-rpath',*opts,'--output',out,f,ok=False)
                assert z.stdout==path+'\n'
                if z.returncode:
                    assert out.read_bytes()==b'sentinel'
                    print(origin,label,mode,'refusal',z.stderr.strip(),flush=True);continue
                b=out.read_bytes();now=present(out);oldbody=b[area]
                assert run(tool,'--print-rpath',out).stdout==text+'\n' and load(out)==19 and load(out,new)==(19 if force else 67)
                if text==path:
                    assert now==active and oldbody==raw[area]
                else:
                    assert now==(False,[]) and not any(oldbody)
                    removed=old/(helper+'.off');(old/helper).rename(removed)
                    try:assert load(out)==67
                    finally:removed.rename(old/helper)
                print(origin,label,mode,'success','raw/elected note', 'retained' if text==path else 'zero/absent','env selection',load(out,new),flush=True)
