"""Arguments: new directory, selected editor, preceding editor, upstream C."""
import json,subprocess,struct,sys
from pathlib import Path
w,new,previous,cpp=map(lambda a:Path(a).absolute(),sys.argv[1:]);w.mkdir(exist_ok=True,parents=True)
s=w/'launch.s';s.write_text('.text\n.global _start\n.hidden _start\n.type _start,%function\n_start:\n mov x0,#37\n mov x8,#93\n svc #0\n.section .note.GNU-stack,"",%progbits\n')
def run(*a):
 p=subprocess.run(a,capture_output=True);return [p.returncode,p.stdout.decode(errors='replace').strip(),p.stderr.decode(errors='replace').strip()]
src=w/'launch';assert run('cc','-shared','-nostdlib','-Wl,-s,-e,_start',s,'-o',src)[0]==0
def hdrs(b):
 pht,sht=struct.unpack_from('<QQ',b,32); pe,pn,se,sn=struct.unpack_from('<4H',b,54)
 phs=[(pht+i*pe,struct.unpack_from('<II6Q',b,pht+i*pe)) for i in range(pn)]
 shs=[struct.unpack_from('<IIQQQQIIQQ',b,sht+i*se) for i in range(sn)]
 return phs,shs
def readfile(p):
 b=p.read_bytes();phs,shs=hdrs(b);sec=next(s for s in shs if s[1]==6);pool=shs[sec[6]]
 out=[]
 for a in range(sec[4],sec[4]+sec[5],16):
  tag,val=struct.unpack_from('<QQ',b,a)
  if tag==0:break
  if tag in (15,29,0x7fffffff):
   toff=pool[4]+val
   end=b.find(b'\0',toff,pool[4]+pool[5]);out.append([tag,val,None if end<0 else b[toff:end].hex()])
 return {'runtime':any(ph[0]==2 for _,ph in phs),'linked':out}
def mutate(mode):
 b=bytearray(src.read_bytes());phs,shs=hdrs(b);phoff,ph=next(x for x in phs if x[1][0]==2);sec=next(s for s in shs if s[1]==6)
 rows=range(sec[4],sec[4]+sec[5],16)
 ix=next(a for a in rows if struct.unpack_from('<Q',b,a)[0]==10)
 struct.pack_into('<Q',b,ix+8,0)
 if mode.startswith('absent'):struct.pack_into('<I',b,phoff,0)
 if mode=='truncated':struct.pack_into('<Q',b,phoff+32,16)
 if 'filter' in mode:
  hole=next(a for a in rows if struct.unpack_from('<Q',b,a)[0]==0)
  struct.pack_into('<QQ',b,hole,0x7fffffff,1)
 p=w/mode;p.write_bytes(b);p.chmod(0o755);return p
result={}
for mode in ('absent','present','truncated','absent-filter','present-filter'):
 p=mutate(mode); row={'source':readfile(p),'original_exec':run(p)}
 for label,exe in [('current',new),('c79',previous),('upstream',cpp)]:
  out=w/(mode+'-'+label);out.write_bytes(b'SENTINEL');cmd=run(exe,'--set-rpath','$ORIGIN/pkg','--output',out,p)
  obs={'cmd':cmd}
  if cmd[0]==0:
   out.chmod(0o755);obs.update(view=readfile(out),read=run(exe,'--print-rpath',out),guest=run(out))
  else: assert out.read_bytes()==b'SENTINEL'
  row[label]=obs
 if mode in ('absent','present'):
  assert row['current']['cmd'][0]==0 and row['current']['guest'][0]==37 and row['current']['read'][:2]==[0,'$ORIGIN/pkg']
  assert row['current']['view']['runtime']==(mode=='present') and not any(y[2] is None for y in row['current']['view']['linked'])
 else: assert row['current']['cmd'][0]!=0
 result[mode]=row
(w/'roles.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS')
