"""Challenge the actual OS-segment observer independently of publication policy."""
import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--apt',type=Path,required=True)
for key in ('sdk','library','out','middle','original'):ap.add_argument('--'+key,type=Path,required=True)
a=ap.parse_args();d=a.out.resolve();d.mkdir()
src=a.apt.read_bytes();sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
def edit(name,rows):
 b=bytearray(src)
 for i,k,off,size in rows:
  base=64+56*i;struct.pack_into('<I',b,base,k);struct.pack_into('<Q',b,base+8,off);struct.pack_into('<Q',b,base+32,size)
 f=d/name;f.write_bytes(b);return f
p=Path(__file__).resolve().parent/'evidence'/'OSProbe.lean'; env=dict(os.environ,LEAN_PATH=str(a.library.resolve()))
results={}
def compare(label,l,r,expected):
 proc=subprocess.run([a.sdk.resolve()/'bin/lean','--run',p,l,r],capture_output=True,env=env,text=True,timeout=30)
 results[label]=dict(left=sha(l.read_bytes()),right=sha(r.read_bytes()),status=proc.returncode,stdout=proc.stdout.strip(),stderr=proc.stderr.strip())
 if expected=='error':assert proc.returncode!=0 and 'outside file' in proc.stderr,(label,results[label])
 else:assert proc.returncode==0 and proc.stdout.strip().endswith(expected),(label,results[label])
compare('literal published pair',a.original,a.middle,'true true')
pair=edit('pair',[(5,0x60000001,1000,8),(6,0x60000002,2000,8)])
swapped=edit('swapped',[(5,0x60000002,2000,8),(6,0x60000001,1000,8)])
compare('same observations reordered',pair,swapped,'false false')
mut=d/'single-byte';b=bytearray(pair.read_bytes());b[1003]^=1;mut.write_bytes(b)
compare('same sizes altered payload byte',pair,mut,'false false')
for name,k,off,sz in [('at-eof',0x60000000,len(src),0),('past-eof',0x60000000,len(src)+1,0),
 ('range-last',0x6fffffff,len(src),0),('excluded-stack',0x6474e551,len(src)+1,0),('excluded-relro',0x6474e552,len(src)+1,0)]:
 f=edit(name,[(6,k,off,sz)]);compare(name,f,f,'error' if name=='past-eof' else 'true true')
(d/'results.json').write_text(json.dumps(results,indent=2)+'\n')
