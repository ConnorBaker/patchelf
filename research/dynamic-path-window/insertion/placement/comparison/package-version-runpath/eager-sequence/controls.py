import argparse,subprocess,os,struct,hashlib,json,concurrent.futures
from pathlib import Path
args=argparse.ArgumentParser()
for name in ('lake','mathlib','imports','original','out'):args.add_argument('--'+name,required=True,type=Path)
opt=args.parse_args()
here=Path(__file__).resolve().parent
d=opt.out.resolve();d.mkdir(parents=True,exist_ok=False)
data=opt.original.read_bytes()
assert hashlib.sha256(data).hexdigest()=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635'
ps=list(struct.iter_unpack('<IIQQQQQQ',data[64:64+7*56]));_,_,do,_,_,dn,*_=next(p for p in ps if p[0]==2)
rows=list(struct.iter_unpack('<QQ',data[do:do+dn]));tag=next(i for i,(tag,_) in enumerate(rows) if tag==0x6ffffff0)
sdk=opt.lake.resolve().parent
env={k:os.environ[k] for k in ['HOME','PATH']};env['LEAN_PATH']=str(opt.imports.resolve())
env['LEAN_PATH']=subprocess.check_output([sdk/'lake','env','printenv','LEAN_PATH'],env=env,cwd=opt.mathlib,text=True).strip()
cases={'native-linked':None,'got':0x1ffc0-6,'phdr':0xb0+8-6,'note':0x1c8-6,'outside-load':0x7fff1000,'no-versym':None,'zero-prefix':None}
def run(t):
 n,b=t;p=d/(n+'.input');out=d/(n+'.middle');end=d/(n+'.final');raw=bytearray(data)
 if n=='no-versym':struct.pack_into('<Q',raw,do+tag*16,0x70000031)
 if n=='zero-prefix':
  relcount=next(i for i,(tag,_) in enumerate(rows) if tag==0x6ffffff9)
  struct.pack_into('<Q',raw,do+relcount*16+8,0)
 if b is not None:struct.pack_into('<Q',raw,do+tag*16+8,b)
 p.write_bytes(raw);cmd=[sdk/'lean','--run',here/'EagerRehomeMain.lean',p,out,end]
 r=subprocess.run(cmd,cwd=opt.mathlib,env=env,text=True,capture_output=True,timeout=350)
 row={'input':hashlib.sha256(raw).hexdigest(),'tag_value':b if b is not None else rows[tag][1],'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'outputs':{k.name:hashlib.sha256(k.read_bytes()).hexdigest() for k in [out,end] if k.exists()}}
 (d/(n+'.json')).write_text(json.dumps(row,indent=2)+'\n');return n,row
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as p:r=dict(p.map(run,cases.items()))
(d/'results.json').write_text(json.dumps(r,indent=2)+'\n')
for name, case in r.items():
    assert case['exit']==0,(name,case['stderr'])
    observed=dict(line.split(' ',1) for line in case['stdout'].splitlines())
    positive=name in {'native-linked','note','no-versym','zero-prefix'}
    assert observed['qualified']==str(positive).lower(),name
    if positive:
        assert len(case['outputs'])==2,name
        assert observed['middle']==observed['original']==observed['removed'],name
    else:
        assert not case['outputs'],name
        if name in {'got','phdr'}:
            assert '(3, 32224)' in observed['original'] and '(3, 31776)' in observed['weaker-middle'],name
            assert observed['weaker-middle']==observed['weaker-removed'],name
assert 'Except.ok none' in r['no-versym']['stdout']
assert '(0, 0), (0, 0), (0, 0)' in r['zero-prefix']['stdout']
