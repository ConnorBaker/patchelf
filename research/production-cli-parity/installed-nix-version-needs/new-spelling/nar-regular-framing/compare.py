#!/usr/bin/env python3
from pathlib import Path
import argparse,hashlib,json,os,re,stat,struct,subprocess
p=argparse.ArgumentParser();p.add_argument('--inputs',required=True,type=Path);p.add_argument('--frame',required=True,type=Path);p.add_argument('--scanner',required=True,type=Path);p.add_argument('--out',required=True,type=Path);a=p.parse_args()
ROOT=a.inputs.resolve();OUT=a.out.resolve();OUT.mkdir(exist_ok=False)
alpha=set(b'0123456789abcdfghijklmnpqrsvwxyz')
sha=lambda x:hashlib.sha256(x).hexdigest()
def string(b):return struct.pack('<Q',len(b))+b+b'\0'*((-len(b))%8)
def framing(data,executable):
 prefix=b''.join(map(string,[b'nix-archive-1',b'(',b'type',b'regular']))
 if executable:prefix+=string(b'executable')+string(b'')
 prefix+=string(b'contents')+struct.pack('<Q',len(data))
 return prefix,b'\0'*((-len(data))%8)+string(b')')
def maxrun(b):
 best=run=0
 for c in b:run=run+1 if c in alpha else 0;best=max(best,run)
 return best
rows=[]
for family in ['cli','lib']:
 raw_inputs=b''.join((ROOT/family/k).read_bytes() for k in ['source','local','normal'])
 refs=[h.decode()+'-candidate' for h in sorted(set(re.findall(rb'/nix/store/([0123456789abcdfghijklmnpqrsvwxyz]{32})-',raw_inputs)))]
 for kind in ['source','local','normal']:
  entry=ROOT/family/kind; f=entry.resolve(strict=True); assert stat.S_ISREG(f.lstat().st_mode); data=f.read_bytes()
  nar=OUT/(family+'-'+kind+'.nar');r=subprocess.run([str(a.frame.resolve()),str(f),str(nar),'65536',*refs],capture_output=True,text=True,check=True)
  p,s=framing(data,bool(f.stat().st_mode&0o100));n=nar.read_bytes();assert n==p+data+s
  assert len(data)<2**56 and p[-1]==0 and s[0] not in alpha and maxrun(p)<32 and maxrun(s)<32
  found={'nar':[],'raw':[]}
  for l in r.stdout.splitlines():category,reference=l.split(' ',1);found[category].append(reference)
  expected=[x for x in refs if x[:32].encode() in data]
  original=subprocess.run([str(a.scanner.resolve()),str(f),*refs],capture_output=True,text=True,check=True).stdout.splitlines()
  assert sorted(original)==sorted(found['nar'])==sorted(found['raw'])==expected
  rows.append({'family':family,'kind':kind,'entry':str(entry),'entry_is_symlink':entry.is_symlink(),'source':str(f),'sha256':sha(data),'size':len(data),'nar_sha256':sha(n),'prefix_size':len(p),'suffix_size':len(s),'prefix_max_base32_run':maxrun(p),'suffix_max_base32_run':maxrun(s),'candidate_count':len(refs),'found':expected,'original_scan_equal':True,'raw_chunk':65536})
  assert f.read_bytes()==data, 'input changed'
  nar.unlink()
(OUT/'report.json').write_text(json.dumps(rows,indent=2)+'\n');print('PASS six installed source/local/normal files; exact NAR framing and original/NAR/raw reference sets')
