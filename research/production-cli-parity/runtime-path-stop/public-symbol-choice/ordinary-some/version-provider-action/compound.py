import json,struct,subprocess,sys
from pathlib import Path
source,ver,prior,guard,editor,out=map(Path,sys.argv[1:]);out.mkdir()
old,new=out/'old',out/'new';old.mkdir();new.mkdir()
for directory,symbol,val in [(old,'libhiapi',35),(new,'libhiapi',73),(new,'libnextx',88),(new,'libthird',99)]:
 subprocess.run(['cc','-shared','-fPIC','-x','c','-','-Wl,--version-script='+str(ver),'-Wl,-soname,'+symbol+'.so','-o',directory/(symbol+'.so')],input=f'int api(void){{return {val};}}',text=True,check=True)
src=out/'source.so';src.write_bytes(source.read_bytes())
def observe(p):
 proc=subprocess.run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).answer())',p],capture_output=True,text=True)
 return [proc.returncode,(proc.stdout or proc.stderr).strip().splitlines()[-1]]
def dem(p):
 b=p.read_bytes();sh=struct.unpack_from('<Q',b,40)[0];sz,num=struct.unpack_from('<HH',b,58);ss=[struct.unpack_from('<II4QII2Q',b,sh+sz*i) for i in range(num)];s=next(x for x in ss if x[1]==0x6ffffffe);pool=ss[s[6]];code=struct.unpack_from('<I',b,s[4]+4)[0];return b[pool[4]+code:].split(b'\0',1)[0].decode()
text=['--set-rpath','$ORIGIN/new']
def replace(a,b):return ['--replace-needed',a+'.so',b+'.so']
r=replace('libhiapi','libnextx');q=replace('libnextx','libthird')
cases=[('front',text+r,88),('back',r+text,88),('chain',text+r+q,88),('cycle',r+replace('libnextx','libhiapi')+text,88),('override',text+r+replace('libhiapi','libthird'),99),('missing',text+q,73),('same',text+replace('libhiapi','libhiapi'),73)]
result=[]
for label,cmd,expected in cases:
 for ed,bin in [('prior',prior),('guard',guard),('updated',editor)]:
  dst=out/(ed+'-'+label+'.so');dst.write_bytes(b'SENTINEL')
  proc=subprocess.run([bin,*cmd,'--output',dst,src],capture_output=True,text=True)
  observed=observe(dst) if not proc.returncode else None
  result.append(dict(case=label,editor=ed,status=proc.returncode,stderr=proc.stderr,provider=dem(dst) if observed else None,guest=observed,sentinel=dst.read_bytes()==b'SENTINEL',expected=expected,source=observe(src)))
(out/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
for x in result:print(x['case'],x['editor'],x['status'],x['guest'],x['provider'])
