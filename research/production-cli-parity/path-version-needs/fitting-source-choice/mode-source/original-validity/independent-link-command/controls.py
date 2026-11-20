"""Observe actual set command, process-resolved providers and both path coordinates."""
import argparse,hashlib,json,os,struct,subprocess,sys
from pathlib import Path
p=argparse.ArgumentParser()
for key in ['editor','fixtures','matched','original','providers','alternate','scanner','out']:p.add_argument('--'+key,required=True,type=Path)
a=p.parse_args()
def sha(b):return hashlib.sha256(b).hexdigest()
def run(cmd,env=None):
 r=subprocess.run([str(i) for i in cmd],env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=90)
 return [r.returncode,r.stdout.decode(errors='replace'),r.stderr.decode(errors='replace')]
key='sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib'
def regions(b):
 so=struct.unpack_from('<Q',b,40)[0]
 def row(i):return struct.unpack_from('<IIQQQQIIQQ',b,so+64*i)
 def section(i):return list(row(i)[4:6])
 return {'verneed':section(7),'sh_link':row(7)[6],'pool':section(row(7)[6]),'dynstr':section(5),'size':len(b)}
def native(file):
 cmd='import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.answer(),d.second_need())'
 return run([sys.executable,'-c',cmd,file],dict(os.environ,LD_LIBRARY_PATH=str(a.alternate.resolve())))
def snap(f):
 b=f.read_bytes();return {'sha256':sha(b),'geometry':regions(b),'nix':run([a.scanner,f,key]),'native':native(f),'print':run([a.editor,'--print-rpath',f])}
cases={'original':a.original,'distinct':a.fixtures/'link-6ffffffe-otherstr.so','matched':a.matched,'self':a.fixtures/'link-6ffffffe-self.so'}
a.out.mkdir(parents=True)
(a.out/'providers').symlink_to(a.providers.resolve())
record={'editor':sha(a.editor.read_bytes()),'sources':{},'results':{}}
for k,old in cases.items():
 source=(a.out/(k+'.so')).resolve(); source.write_bytes(old.read_bytes()); record['sources'][k]=snap(source)
 for name,opts in [('runpath',[]),('rpath',['--force-rpath'])]:
  f=(a.out/(k+'-'+name+'.out')).resolve();sent=b'preexisting destination\n';f.write_bytes(sent)
  ret=run([a.editor,*opts,'--set-rpath','$ORIGIN/providers','--output',f,source]);out=f.read_bytes()
  record['results'][k+'-'+name]={'command':ret,'sentinel':out==sent,'output':None if out==sent else snap(f)}
  assert source.read_bytes()==old.read_bytes()
(a.out/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
