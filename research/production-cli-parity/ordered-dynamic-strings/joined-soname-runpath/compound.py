"""Compare normal ordered SONAME/path operations and retain raw command outcomes."""
import argparse,hashlib,json,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('c','before','joined','apt','bluetooth','out'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir()
def sha(b):return hashlib.sha256(b).hexdigest()
def tags(path):
    out=subprocess.check_output(['readelf','-dW',path],stderr=subprocess.STDOUT,text=True)
    return [(m[1],m[2]) for m in re.finditer(r'\((NEEDED|SONAME|RPATH|RUNPATH)\).*?\[(.*?)\]',out)]
rows={}
for label,src in [('apt',a.apt),('bluetooth',a.bluetooth)]:
  for req in ['set','remove','query']:
    for role,exe in [('c',a.c),('before',a.before),('joined',a.joined)]:
      dest=a.out/(label+'-'+req+'-'+role)
      dest.write_bytes(b'sentinel'); before=sha(src.read_bytes())
      flags=['--set-soname','joint.so']
      if req=='set':flags+=['--set-rpath','libc.so.6']
      if req=='remove':flags+=['--remove-rpath']
      if req=='query':flags=['--print-soname','--print-rpath']+flags+['--set-rpath','libc.so.6']
      r=subprocess.run([exe,*flags,'--output',dest,src],capture_output=True)
      assert sha(src.read_bytes())==before
      fields=tags(dest) if r.returncode==0 else []
      if r.returncode==0:
        assert ('SONAME','joint.so') in fields,(label,req,role,fields)
        assert [('RUNPATH','libc.so.6')]==[x for x in fields if x[0] in ('RUNPATH','RPATH')] if req!='remove' else not any(x[0] in ('RUNPATH','RPATH') for x in fields)
      else:assert dest.read_bytes()==b'sentinel'
      rows[label,req,role]=[r.returncode,r.stdout.hex(),r.stderr.hex(),sha(dest.read_bytes()),fields]
for label in ('apt','bluetooth'):
  for req in ('set','remove','query'):
    assert rows[label,req,'before']==rows[label,req,'joined'],(label,req)
print(json.dumps({'results':{'/'.join(k):v for k,v in rows.items()},'executables':{k:sha(exe.read_bytes()) for k,exe in [('C',a.c),('before',a.before),('joint',a.joined)]}},indent=2))
