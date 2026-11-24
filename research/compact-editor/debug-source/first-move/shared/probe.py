from pathlib import Path
import os,struct,sys
from packages import table,run
from debug_move import OBSERVER
F=0x6ffffffb

def fixtures(d):
 d.mkdir(exist_ok=True);p=d/'package';p.mkdir(exist_ok=True)
 lib=p/'provider.so';app=d/'load'
 run('cc','-shared','-nostdlib','-fPIC','-Wl,-soname,provider.so','-x','c','-','-o',lib,data='int value(void){return 73;}')
 run('cc','-x','c','-','-ldl','-o',app,data=OBSERVER)
 for relro in (False,True):
  for flags in (False,True):
   for debug in (False,True):
    label=('-'.join([('relro' if relro else 'norelro'),('existing' if flags else 'first'),('debug' if debug else 'none')]))
    src=p/(label+'.so')
    run('cc','-nostdlib','-fPIC','-shared','-fuse-ld=bfd','-Wl,-z,separate-code,--spare-dynamic-tags=0',
     '-Wl,-z,'+('relro' if relro else 'norelro'),'-Wl,-z,'+('now' if flags else 'lazy'),'-Wl,-Bsymbolic',
     '-Wl,-rpath,$ORIGIN','-x','c','-','-x','none','-L'+str(p),'-l:provider.so','-o',src,
     data='extern int value(void);int call(void){return value();}')
    raw=bytearray(src.read_bytes());i,dyn,l,rs,sp=table(raw)
    assert sp==0 and any(t==F for t,v in rs)==flags and not any(t==21 for t,v in rs)
    if debug:
     ix=next(j for j,(t,v) in enumerate(rs) if t==16)
     struct.pack_into('<Q',raw,dyn[2]+16*ix,21);src.write_bytes(raw)
    yield label,src,app

def probe(d,tools):
 for label,src,app in fixtures(d):
  def observe(f):
   _,p,l,rs,_=table(f.read_bytes());return p,l,rs,run(app,f,str(next(v for t,v in rs if t==5))).stdout.strip()
  p,l,rs,source=observe(src)
  print(label,'source',source)
  for name,tool in tools:
   for keep in (False,True):
    out=src.parent/'after.so';out.write_bytes(b'sentinel')
    ev=run(tool,*(['--no-clobber-old-sections'] if keep else []),'--no-default-lib','--output',out,src,check=False)
    if ev.returncode: 
     assert out.read_bytes()==b'sentinel'; print(label,name,int(keep),'refused',ev.stderr.strip());continue
    q,t,after,obs=observe(out)
    assert next(v for k,v in after if k==F)&2048
    print(label,name,int(keep),('moved' if q[2:4]!=p[2:4] else 'fixed'),obs)
if __name__=='__main__':probe(Path(sys.argv[1]),[(str(i),Path(a)) for i,a in enumerate(sys.argv[2:])])
