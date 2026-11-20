"""Read application bytes at their original fixed offset, and re-elect each program-note payload."""
import hashlib
import json
import os
from pathlib import Path
import resource
import struct
import subprocess
import sys

resource.setrlimit(resource.RLIMIT_CORE,(0,0))
work, root, exe, ref, label = sys.argv[1:]
root=Path(root)
out=Path(work)/label
out.mkdir()
rows=json.loads((root/'cases.json').read_text())
word='application-owned-bytes-read-by-the-running-ELF'
inputs=[(r['label'],Path(r['original']),r['argv']) for r in rows]
inputs += [('checked-'+r['label'],root/('checked-'+r['label']),r['argv']) for r in rows[:2]]
inputs += [
 ('valid-bti',root/'bti/linked/original',['2680',word]),
 ('force-bti-original',root/'bti/inputs/original',['2680',word]),
 ('double-note',root/'two-owners',['3612',word]),
 ('opaque',root/'role-group/unknown',['3612',word]),
]
def run(args,env=None):
    q=subprocess.run(args,capture_output=True,env=env,timeout=30)
    return dict(rc=q.returncode,out=q.stdout.decode(errors='replace'),err=q.stderr.decode(errors='replace'))
def observe(f,args):
    raw=f.read_bytes()
    pht=struct.unpack_from('<Q',raw,32)[0]
    stride,total=struct.unpack_from('<HH',raw,54)
    heads=[struct.unpack_from('<IIQQQQQQ',raw,pht+i*stride) for i in range(total)]
    records=[]
    for i,(typ,fl,off,addr,_,size,mem,align) in enumerate(heads):
        if typ in (4,0x6474e553,0x600000fb):
            records.append(dict(index=i,kind=hex(typ),offset=off,addr=addr,size=size,aligned=align,payload=raw[off:off+size].hex()))
    return dict(sha=hashlib.sha256(raw).hexdigest(),guest=run([f,*args]),loader=run([f,*args],dict(os.environ,LD_PRELOAD=str(root/'table.so'))),path=run([ref,'--print-rpath',f]),notes=records,readelf=run(['readelf','-nW',f]))
def afterStrip(f,args,name):
    dst=out/(name+'-stripped')
    z=run(['strip','--strip-debug','-o',dst,f])
    if z['rc']:return dict(strip=z)
    dst.chmod(0o755)
    return dict(strip=z,obs=observe(dst,args))
cases={}
for name,src,args in inputs:
    s=observe(src,args)
    row=dict(file=str(src),source=s,sourceStrip=afterStrip(src,args,name),commands={})
    for mode,opts in [('plain',[]),('forced',['--force-rpath']),('compound',['--print-rpath']),('debug',['--debug'])]:
        for length,path in [('short','/n'),('grow','/lib/'+'z'*200)]:
            tag=mode+'-'+length; dst=out/(name+'-'+tag)
            cli=[exe,*opts,'--set-rpath',path,'--output',str(dst),str(src)]
            call=run(cli)
            el=dict(request=path,argv=cli,status=call,exists=dst.exists())
            if call['rc']==0 and dst.is_file():
                el['obs']=observe(dst,args)
                el['after']=afterStrip(dst,args,name+'-'+tag)
            row['commands'][tag]=el
    assert observe(src,args)['sha']==s['sha']
    cases[name]=row
    (out/'observations.json').write_text(json.dumps(cases,indent=2)+'\n')
