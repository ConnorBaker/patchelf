"""Run the normal Main, compare outputs with the independently reopened class result."""
import argparse,hashlib,json,subprocess,os
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('stage',type=Path);p.add_argument('tier');p.add_argument('sdk',type=Path)
a=p.parse_args();w=a.stage; env=dict(os.environ,LEAN_PATH=str(w/a.tier))
rows=[]
for source in ['free.elf.shared','free.elf.separate','provider.elf.prepared.shared','provider.elf.prepared.separate','same-index','other-index','free.elf','occupied.elf','provider.elf.prepared','provider.elf.occupied']:
    for force in (True,False):
        mode='force' if force else 'default'
        is_alias=source in ('same-index','other-index')
        added=source.endswith(('.shared','.separate')) or is_alias
        raw='$ORIGIN/libss' if (is_alias or (added and source.startswith('provider'))) else '/nonexistent:$ORIGIN/libs'
        dst=w/(source+'.'+mode+'.'+a.tier)
        cmd=[a.sdk/'lean','--load-dynlib='+str(w/'posix.so'),'--load-dynlib='+str(w/'vm-argument.so'),'--run',w/'Public.lean']
        cmd+=(['--force-rpath'] if force else [])+['--set-rpath',raw,'--output',str(dst),str(w/source)]
        r=subprocess.run(cmd,env=env,capture_output=True)
        assert r.returncode==0,(source,r.stderr)
        ref=w/(source+('.proposed' if is_alias else '.'+mode+('.proposed' if added else '.reference')))
        if not is_alias or force: assert dst.read_bytes()==ref.read_bytes(),source
        rows.append(dict(source=source,mode=mode,request=raw,sourceSHA=hashlib.sha256((w/source).read_bytes()).hexdigest(),outputSHA=hashlib.sha256(dst.read_bytes()).hexdigest(),size=dst.stat().st_size))
(w/(a.tier+'-cases.json')).write_text(json.dumps(rows,indent=2)+'\n')
