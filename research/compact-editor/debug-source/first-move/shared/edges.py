import sys,struct
from pathlib import Path
from packages import run,table,sections

def trial(work,tools):
 p=work/'package';source=p/'relro-first-none.so';b=source.read_bytes();_,d,load,old,_=table(b)
 floor=load[2]//4096*4096
 ss=sections(b);off=struct.unpack_from('<Q',b,40)[0];w,count,strings=struct.unpack_from('<HHH',b,58)
 ix=next(i for i,s in enumerate(ss) if b.startswith(b'.comment\0',ss[strings][4]+s[0]))
 info=ss[ix];comment=b[info[4]:info[4]+info[5]];L=d[5]+16
 for name,start,size in [('file-before',load[2]-L,info[5]),('whole-prefix',floor,load[2]-floor)]:
  data=bytearray(b);assert not any(data[start:start+len(comment)])
  data[start:start+len(comment)]=comment
  struct.pack_into('<QQ',data,off+ix*w+24,start,size)
  (p/(name+'.so')).write_bytes(data)
 def observe(file):
  _,_,_,rows,_=table(file.read_bytes());i=next(v for k,v in rows if k==5)
  return run(work/'load',file,str(i)).stdout.strip()
 probe=work/'names'
 run('cc',Path(__file__).with_name('names.c'),'-ldl','-o',probe)
 originalOutputs={}
 for src in (p/'file-before.so',p/'whole-prefix.so',p/'relro-first-none.so',p/'norelro-existing-none.so'):
  print(src.name,'source',observe(src))
  for label,tool in tools:
   for keep in (False,True):
    for action in (['--no-default-lib'],['--add-debug-tag'],['--add-needed','provider.so'],['--set-soname','libdemo.so'],['--add-needed','provider.so','--no-default-lib']):
     out=p/'after';out.write_bytes(b'sentinel')
     cmd=[tool,*(['--no-clobber-old-sections'] if keep else []),*action,'--output',out,src]
     res=run(*cmd,check=False)
     if res.returncode:
      assert out.read_bytes()==b'sentinel';print(src.name,label,int(keep),action,'refused',res.stderr.strip());continue
     _,q,_,rs,_=table(out.read_bytes())
     actual=run(probe,out).stdout.splitlines()
     names=['1 provider.so']*(1+int('--add-needed' in action))
     if '--set-soname' in action: names+=['14 libdemo.so']
     assert sorted(actual)==sorted(names),(label,actual,names)
     if '--no-default-lib' in action:assert next(v for t,v in rs if t==0x6ffffffb)&2048
     key=src.name,keep,tuple(action)
     if label=='joined': originalOutputs[key]=out.read_bytes()
     exact=originalOutputs.get(key)==out.read_bytes()
     print(src.name,label,int(keep),action,observe(out),q[2],'names',actual,'sameFile',exact)
     if src.name.startswith(('file-', 'whole-')):
      orig=src.read_bytes()
      claim=sections(orig)[ix];after=sections(out.read_bytes())[ix]
      retained=orig[claim[4]:claim[4]+claim[5]]==out.read_bytes()[after[4]:after[4]+after[5]]
      if label in ['old','joined','candidate']: assert retained
if __name__=='__main__':trial(Path(sys.argv[1]),list(zip(['c++','old','joined','adjacent','candidate'],(Path(a) for a in sys.argv[2:]))))
