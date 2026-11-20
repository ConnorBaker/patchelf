import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('root','source','cli','label'):p.add_argument('--'+k,required=True)
a=p.parse_args()
W=Path(a.root)/a.label;W.mkdir(exist_ok=False)
src=Path(a.source).read_bytes();sht=struct.unpack_from('<Q',src,40)[0]
H=lambda i:sht+64*i
TEXT='GLIBCXX_3.4.32'
def word(b,off,n,width=8):struct.pack_into({4:'<I',8:'<Q'}[width],b,off,n)
def command(cmd):
 r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=40);return [r.returncode,r.stdout.decode(errors='backslashreplace').splitlines()[:1],r.stderr.decode(errors='backslashreplace').splitlines()[:2]]
def sha(b):return hashlib.sha256(b).hexdigest()
labels=['decoy1518','decoy1519','decoy1540','decoy1541','point65007','point65008','duplicateDYNAMIC','duplicateDYNSYM','linkDYNAMIC','linkDYNSYM','extent1554','extent1555','sectionOnly','needed1703']
report={}
for label in labels:
 d=W/label;d.mkdir();b=bytearray(src)
 if label.startswith('decoy'):word(b,H(26)+32,int(label[5:]))
 if label.startswith('point'):
  word(b,H(25)+24,int(label[5:]));word(b,H(25)+32,0)
 if label.startswith('duplicate'):
  i=21 if label.endswith('DYNAMIC') else 5;b[H(25)+4:H(25)+64]=b[H(i)+4:H(i)+64]
 if label.startswith('link'):word(b,H(21 if label.endswith('DYNAMIC') else 5)+40,26,4)
 if label.startswith('extent'):
  j=next(i for i in range(64480,64976,16) if struct.unpack_from('<Q',b,i)[0]==10)
  word(b,j+8,int(label[6:]))
 if label=='sectionOnly':word(b,64+56*4,0,4)
 if label=='needed1703':
  j=next(i for i in range(64480,64976,16) if struct.unpack_from('<Q',b,i)[0]==1);word(b,j+8,1703);word(b,H(26)+32,4096)
 inp=d/'in';inp.write_bytes(b);inp.chmod(0o755)
 r={'in':sha(b),'original':command([inp,'--version']) if label!='sectionOnly' else None}; report[label]=r
 for stage,args,initial in [('set',['--set-rpath',TEXT],inp),('repeat',['--set-rpath',TEXT],d/'set'),('remove',['--remove-rpath'],d/'set')]:
  if not initial.exists():continue
  o=d/stage;o.write_bytes(b'dest-sentinel')
  result=command([a.cli,*args,'--output',o,initial]);out=o.read_bytes();r[stage]={'command':result,'sha':sha(out),'unchanged':out==initial.read_bytes()}
  if result[0]:assert out==b'dest-sentinel';o.unlink();continue
  o.chmod(0o755);r[stage]['print']=command([a.cli,'--print-rpath',o])
  if label!='sectionOnly':r[stage]['exec']=command([o,'--version'])
 assert inp.read_bytes()==b
 (W/'results.json').write_text(json.dumps(report,indent=2)+'\n')
 print(label,[(k,v['command'][0],v.get('print',[None])[0]) for k,v in r.items() if isinstance(v,dict)],flush=True)
