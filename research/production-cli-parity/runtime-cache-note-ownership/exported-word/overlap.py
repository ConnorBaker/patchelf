from cases import D,base,load,sections
from pathlib import Path
import struct,hashlib,os,sys,subprocess,json
fs=[]
old=(D/'storepath').read_text().strip()
for kind in ['exact-runtime','exact-named','exact-both','exact-neither']:
 src=D/(kind+'.so'); b=bytearray(src.read_bytes())
 text=next(z for z in sections(b) if z[0]==b'.text')[2]
 note=next(z for z in sections(b) if z[0].endswith(b'nixos.ldcache'))[2]
 va=note[3]+8
 addr=text[3]
 imm=va-addr
 assert addr==0x310 and imm%4==0 and abs(imm)<2**20
 struct.pack_into('<II',b,text[4],0x18000000|((imm//4)&0x7ffff)<<5,0xd65f03c0)
 f=D/(kind+'.watch');f.write_bytes(b);fs.append(f)
def read(f):
 env={'LD_LIBRARY_PATH':str(load.parent.parent),'LD_DEBUG':'libs','LC_ALL':'C'}
 p=subprocess.run([load,'--inhibit-cache',base/'driver',f],env=env,capture_output=True,text=True,timeout=10)
 return dict(sha=hashlib.sha256(f.read_bytes()).hexdigest(),answer=p.stdout.strip(),rc=p.returncode,provider=next((l.split('calling init: ')[-1] for l in p.stderr.splitlines() if 'calling init:' in l and 'libdependency.so' in l),None))
if sys.argv[1]=='gen':
 print('\n'.join(map(str,fs)))
else:
 rows=[]
 for f in fs:
  row={'input':f.name,'before':read(f)}
  for action,flags in [('same',['--force-rpath','--set-rpath',old]),('changed',['--set-rpath',old+':'+old])]:
   row[action]={}
   for k,tool in {'cpp':os.environ['CPP'],'f676':os.environ['F676'],'acf1':None}.items():
    out=Path(str(f)+'.'+action+'.'+k)
    if tool is not None: proc=subprocess.run([tool,*flags,'--output',out,f],capture_output=True,text=True)
    if out.exists(): row[action][k]=read(out)
  rows.append(row)
 (D/'watched.json').write_text(json.dumps(rows,indent=2)+'\n')
 for r in rows:print(r['input'],r['before']['answer'],[(a,k,v['answer'],v['rc'],v['provider']) for a in ('same','changed') for k,v in r[a].items()])
