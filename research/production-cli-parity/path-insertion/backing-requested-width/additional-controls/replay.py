"""Matched origin-election and command replay on the same original bytes."""
from pathlib import Path
import argparse,json,os,subprocess,struct,hashlib
p=argparse.ArgumentParser()
for k in ('old','new','lean','edges','ordinary','needed','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();root=Path(__file__).resolve().parent;o=a.out.resolve();o.mkdir();sent=b'EXISTING DESTINATION'
def sha(b):return hashlib.sha256(b).hexdigest()
cases={}
def include(k,path,flags):
    f=o/k;f.write_bytes(path.read_bytes());cases[k]=(f,flags)
for n in ('absent','double','partial'):include('edge-'+n,a.edges/(n+'.elf'),['--set-rpath',b'\xff'])
for n in ('absent-both','complete-terminator','partial-terminator','split-padding','empty-plt','dangling-plt','zero-dynamic-extent'):
    include(n,a.ordinary/n,['--set-rpath',b'\xff'])
for n in ('original-consumer','split-consumer','repeated-needed','divergent-consumer','zero-count-consumer'):
    include(n,a.needed/n,['--replace-needed','libalpha.so','alpha.so'])
b=(a.needed/'original-consumer').read_bytes();ph,sh=struct.unpack_from('<QQ',b,32);ps,pn,ss,sn=struct.unpack_from('<4H',b,54)
dp,=[ph+j*ps for j in range(pn) if struct.unpack_from('<I',b,ph+j*ps)[0]==2];d,size=[struct.unpack_from('<Q',b,dp+x)[0] for x in (8,32)]
tags={}
for t in range(d,d+size,16):
 k,v=struct.unpack_from('<QQ',b,t)
 if k==0:break
 tags.setdefault(k,[]).append(t)
for label,mods in {
 'missing-runtime-strtab':[(tags[5][0],0x70000101)],
 'duplicate-runtime-strtab':[(tags[10][0],5)],
 'zero-runtime-strtab':[(tags[10][0]+8,0)],
 'empty-dynamic-extent':[(dp+32,0)],
}.items():
    q=bytearray(b)
    for at,v in mods:struct.pack_into('<Q',q,at,v)
    f=o/label;f.write_bytes(q);cases[label]=(f,['--replace-needed','libalpha.so','alpha.so'])
def run(cmd,**kw):return subprocess.run(cmd,capture_output=True,**kw)
r={'readers':sha((root/'Readers.lean').read_bytes()),'builds':{},'cases':{}}
for label,repo in [('old',a.old),('new',a.new)]:
    repo=repo.resolve();tool=repo/'.lake/build/bin/patchelf'
    r['builds'][label]={'commit':run(['git','-C',repo,'rev-parse','HEAD'],check=True).stdout.decode().strip(),'sha256':sha(tool.read_bytes())}
    env=os.environ|{'LEAN_PATH':str(repo/'.lake/build/lib/lean')+':'+str(repo/'.lake/packages/Cli/.lake/build/lib/lean')}
    records=run([a.lean,'--run',root/'Readers.lean',*[x[0] for x in cases.values()]],env=env,check=True).stdout.decode().split('BEGIN CASE\n')[1:]
    assert len(records)==len(cases)
    for (k,(f,flags)),reads in zip(cases.items(),records):
        paths=r['cases'].setdefault(k,{'sha256':sha(f.read_bytes()),'flags':[arg.hex() if isinstance(arg,bytes) else arg for arg in flags]})
        dst=o/(k+'-'+label);dst.write_bytes(sent)
        result=run([tool,*flags,'--output',dst,f])
        report={'readers':reads,'read_sha256':sha(reads.encode()),'exit':result.returncode,'out':sha(dst.read_bytes()),'stderr':result.stderr.decode(),'sentinel':dst.read_bytes()==sent}
        assert report['sentinel']==bool(result.returncode)
        if label=='new':assert report==paths['matched'],(k,report,paths['matched'])
        else:paths['matched']=report
        assert sha(f.read_bytes())==paths['sha256']
(o/'receipt.json').write_text(json.dumps(r,indent=2)+'\n')
