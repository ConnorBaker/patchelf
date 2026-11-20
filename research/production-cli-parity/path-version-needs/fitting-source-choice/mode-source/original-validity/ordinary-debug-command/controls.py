"""Exercise ordinary debug dispatch while retaining stderr and every produced byte digest."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for f in ('source','matched','self','scanner','editor','out','alternate','providers'):
 p.add_argument('--'+f,required=True,type=Path)
p.add_argument('--object-only',type=Path)
a=p.parse_args()
root=a.out.resolve();root.mkdir()
(root/'providers').symlink_to(a.providers.resolve())
sha=lambda b:hashlib.sha256(b).hexdigest()
def call(args,env):
 r=subprocess.run(args,capture_output=True,env=env,timeout=60,cwd=root)
 return r.returncode,r.stdout,r.stderr
def text(b):return b.decode('ascii','backslashreplace')
key=b'sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib'
requests={'providers':b'$ORIGIN/providers','raw-ff':b'$ORIGIN/\xff','replacement-char':'$ORIGIN/\ufffd'.encode()}
env0={k:v for k,v in os.environ.items() if k!='PATCHELF_DEBUG'}
tests=[('silent',None,0),('env-empty','',0),('env-one','1',0),('flag-first',None,1),('flag-last',None,2),('both-empty','',2)]
cases={}; md={}
sources=[('object-only',a.object_only)] if a.object_only else [('canonical',a.source),('matching-link',a.matched),('self',a.self)]
for label,src in sources:
 b=src.read_bytes();md[label]=sha(b)
 s=(root/(label+'.so'));s.write_bytes(b)
 for path in (requests if label=='canonical' else ['providers']):
  for mode in (['rpath','runpath'] if path=='providers' else ['rpath']):
   prefix=[b'--force-rpath'] if mode=='rpath' else []
   for test,val,flag in tests:
    env=env0 if val is None else dict(env0,PATCHELF_DEBUG=val)
    cmd=prefix+[b'--set-rpath',requests[path],b'--output',b'output.so']
    if flag==1:cmd=[b'--debug']+cmd
    if flag==2:cmd += [b'--debug']
    cmd += [os.fsencode(s.name)]
    outfile=root/'output.so';sent=b'untouched existing destination\n';outfile.write_bytes(sent)
    rc,stdout,stderr=call([a.editor.resolve(),*cmd],env)
    out=outfile.read_bytes(); preserved=out==sent
    row={'exit':rc,'stdout':text(stdout),'stderr':text(stderr),'sentinel':preserved,'output':sha(out)}
    if not preserved:
     printRc,sp,ep=call([a.editor.resolve(),'--print-rpath','output.so'],env0)
     sr,scan,se=call([a.scanner.resolve(),'output.so',key],env0)
     row.update(printedHex=sp.hex(),printExit=printRc,scanner=text(scan),scanExit=sr)
     if path=='providers':
      probe="import ctypes; d=ctypes.CDLL('./output.so'); print(d.answer(),"+("ctypes.c_ubyte.in_dll(d,'second_need').value" if label=='object-only' else "d.second_need()")+")"
      r,so,err=call(['python3','-c',probe],dict(env0,LD_LIBRARY_PATH=str(a.alternate.resolve())))
      row.update(guest=[r,text(so),text(err)])
    assert s.read_bytes()==b
    cases['/'.join([label,path,mode,test])]=row
record={'product':sha(a.editor.read_bytes()),'inputs':md,'cases':cases}
(root/'report.json').write_text(json.dumps(record,indent=2)+'\n')
