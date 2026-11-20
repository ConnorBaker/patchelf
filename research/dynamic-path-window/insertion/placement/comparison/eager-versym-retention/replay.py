"""Check actual Ready terms, both normal profiles and the four elected observations."""
from pathlib import Path
import argparse,ast,concurrent.futures,gzip,hashlib,json,os,struct,subprocess,sys,tempfile
here=Path(__file__).resolve().parent;old=here.parent/'relocation-choice-independent';sys.path.insert(0,str(old))
from records import dynamic,records,with_ordinal
p=argparse.ArgumentParser()
for n in ('lake','mathlib','imports','out'):p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();out=Path(tempfile.mkdtemp(prefix='eager caller ',dir=a.out.resolve()))
e={k:v for k,v in os.environ.items() if k in ('HOME','LANG','LC_ALL','TMPDIR','PATH')};e['LEAN_PATH']=str(a.imports)
e['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],env=e,cwd=a.mathlib,text=True).strip()
def run(module,*args):
    return subprocess.run([a.lake.with_name('lean'),'--run',here/(module+'.lean'),*args],cwd=out,env=e,text=True,capture_output=True,timeout=180)
sha=lambda b:hashlib.sha256(b).hexdigest()
b=Path('/usr/bin/apt').read_bytes();assert sha(b)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
ph=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54)
dy,=[r for i in range(n) if (r:=struct.unpack_from('<IIQQQQQQ',b,ph+i*stride))[0]==2]
tags={}
for i in range(dy[2],dy[2]+dy[5],16):
    t=struct.unpack_from('<Q',b,i)[0]
    if not t:break
    tags[t]=i
def put(b,p,v):
    k=bytearray(b);struct.pack_into('<Q',k,p,v);return bytes(k)
ct,vs=tags[0x6ffffff9],tags[0x6ffffff0];main,plt=records(b)
large=with_ordinal(b,main[0],0xfffffffe)
inputs={'apt':b,'changed-alias':put(b,vs+8,3700),'same-alias':put(b,vs+8,3712),'counted':large,
 'uncounted':put(large,ct+8,0),'absent':put(put(large,ct+8,0),vs,0x7000ff00)}
for h,v in inputs.items():(out/h).write_bytes(v)
ref='$ORIGIN/lib';lib='libc.so.6'
cases=[('apt',ref,'fresh',True),('apt',lib,'stored',True),('changed-alias',ref,'fresh',False),
 ('changed-alias',lib,'stored',True),('same-alias',ref,'fresh',False),('counted',ref,'fresh',True),
 ('uncounted',ref,'fresh',False),('absent',ref,'fresh',True)]
def execute(c):
    name,text,policy,allow=c;row=dict(input=name,text=text,policy=policy,source=sha(inputs[name]),allow_eager=allow)
    proof=run('EagerReadyMain',policy,name,text);row['source_ready']=[proof.returncode,proof.stdout.strip(),proof.stderr.strip()]
    assert (proof.returncode==0)==allow,(c,row)
    if allow:assert proof.stdout.strip()=='source Ready'
    for mode in ('names','eager'):
        target=mode+' output '+name+' '+policy;f=out/target;sent=b'preserve destination';f.write_bytes(sent)
        r=run('EagerRunpathMain',mode,name,target,text);data=f.read_bytes();assert (out/name).read_bytes()==inputs[name]
        info=dict(exit=r.returncode,stdout=r.stdout.strip(),stderr=r.stderr.strip());row[mode]=info
        if mode=='names' or allow:
            assert r.returncode==0 and r.stdout.strip().endswith('.'+policy),(c,mode,info)
            info.update(filename=target,target=sha(data))
        else:
            assert r.returncode!=0 and 'violates elected observation profile' in r.stderr and data==sent,(c,mode,info)
    if allow:assert row['eager']['target']==row['names']['target']
    return row
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:cases=list(ex.map(execute,cases))
files=list(inputs)+[o[m]['filename'] for o in cases for m in ('eager','names') if o[m]['exit']==0]
r=run('comparison/Inspect',*files);assert r.returncode==0,(r.stdout,r.stderr)
lines=r.stdout.splitlines();assert len(lines)==4*len(files),(len(lines),len(files),r.stdout[:200])
def value(s):return s if s.startswith('ERROR') or s=='ABSENT' else ast.literal_eval(s)
views={f:list(map(value,lines[4*i:4*i+4])) for i,f in enumerate(files)}
for c in cases:
    src=views[c['input']]
    for m in ('names','eager'):
        info=c[m]
        if info['exit']:continue
        dst=views[info['filename']];assert src[0][0]==[] and dst[0][0]==[(29,list(c['text'].encode()))]
        assert src[0][1:]==dst[0][1:] and src[1:3]==dst[1:3]
        info['same_versions']=src[3]==dst[3]
        if m=='eager':assert info['same_versions'] and not str(src[3]).startswith('ERROR')
assert not cases[2]['names']['same_versions'] and cases[4]['names']['same_versions']
assert views['uncounted'][3].startswith('ERROR') and views['absent'][3]=='ABSENT'
(out/'review.json.gz').write_bytes(gzip.compress(json.dumps(dict(cases=cases,views=views),sort_keys=True).encode(),mtime=0))
print(out/'review.json.gz')
