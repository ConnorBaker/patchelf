"""Check ordinary provider replacement against original logical demands on AArch64 Linux."""
import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from fixtures import make
from observe import roles, read, reorder

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def loaded(file,libs):
    child="""import ctypes,json,os,sys
obj=ctypes.CDLL(sys.argv[1],mode=getattr(os,sys.argv[2]))
print(json.dumps([obj.call(),sorted({line.split()[-1].split('/')[-1] for line in open('/proc/self/maps') if any(x in line for x in ('/libfrom.so','/libdest.so','/libother.so'))})]))"""
    env={k:v for k,v in os.environ.items() if k not in ('LD_PRELOAD','LD_AUDIT','LD_BIND_NOW','LD_LIBRARY_PATH')}
    env['LD_LIBRARY_PATH']=str(libs)
    result={}
    for mode in ('RTLD_LAZY','RTLD_NOW'):
        p=subprocess.run([sys.executable,"-c",child,file,mode],env=env,text=True,capture_output=True)
        result[mode]=[p.returncode,json.loads(p.stdout) if p.returncode==0 else p.stderr[-400:]]
    return result

def logical(value):
    return {k:v for k,v in value.items() if k!='positions'}

def expected(source,old,new):
    rename=lambda s:new if s==old else s
    return {'needed':[rename(s) for s in source['needed']],
            'demands':[[version,rename(file),aux] for version,file,aux in source['demands']]}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('lean','editor','output'):p.add_argument(n,type=Path)
    a=p.parse_args();dest=a.output.resolve();dest.mkdir();libs=dest/'lib';make(libs)
    roster=[]; answers={}; result={}
    for storage in ('absent','stored'):
        original=libs/(storage+'.so')
        for placement in ('gnu','roots-first'):
            source=original
            if placement=='roots-first':
                source=libs/(storage+'-roots-first.so');source.write_bytes(reorder(original.read_bytes()))
            before=source.read_bytes();sroles=roles(before);src_sha=sha(source);src_run=loaded(source,libs)
            for action,old,new in [('equal-length','libfrom.so','libdest.so'),('growing','libfrom.so','libextended-new-provider.so'),('missing-input','missing.so','libdest.so')]:
                label='/'.join([storage,placement,action]);target=dest/(label.replace('/','-')+'.so');target.write_bytes(b'sentinel')
                run=subprocess.run([a.editor,'--replace-needed',old,new,'--output',target,source],capture_output=True,text=True)
                row=result[label]=dict(source=src_sha,request=[old,new],status=run.returncode,stderr=run.stderr,output=sha(target),original_loader=src_run,roles={})
                assert sha(source)==src_sha
                if run.returncode:row['destination_unchanged']=target.read_bytes()==b'sentinel';continue
                after=target.read_bytes();troles=roles(after);row['loader']=loaded(target,libs)
                for role in sroles:
                    orig=read(before,sroles[role]);want=expected(orig,old,new)
                    try: got=read(after,troles[role])
                    except ValueError as e: got={'error':str(e)}
                    r=row['roles'][role]=dict(before=orig,desired=want,after=got,match=logical(got)==want)
                    for stage,file,geom,names,reference in [('original',source,sroles[role],('',''),orig),('desired',source,sroles[role],(old,new),want),('after',target,troles[role],('',''),got)]:
                        if 'demands' not in reference:continue
                        key='/'.join([label,role,stage]);answers[key]=reference['demands']
                        roster.append('\t'.join([key,str(file),*names,*map(str,geom[:5])]))
    roster_file=dest/'roster.tsv';roster_file.write_text('\n'.join(roster)+'\n')
    actual=subprocess.check_output([a.lean,'--run',Path(__file__).with_name('Demands.lean'),roster_file],text=True)
    actual={row.split('\t',1)[0]:json.loads(row.split('\t',1)[1]) for row in actual.splitlines()}
    assert actual==answers
    receipt={'editor':sha(a.editor),'lean_reads_checked':len(actual),'cases':result}
    (dest/'result.json').write_text(json.dumps(receipt,indent=2)+'\n')
    for k,r in result.items():print(k,r['status'],[v['match'] for v in r['roles'].values()],r.get('loader'))
