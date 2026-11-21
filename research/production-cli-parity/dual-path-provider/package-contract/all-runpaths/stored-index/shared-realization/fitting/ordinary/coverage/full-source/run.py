"""Run the authentic joined source qualifier and flagFile on the ten preselected originals."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile
import time

here=Path(__file__).resolve().parent
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read_json(p):return json.loads(p.read_bytes())

def run(sdk,upper,lower):
    command=here.parent.parent/'command'
    case_file=upper/'VerifyCommand.lean'
    assert digest(case_file)==digest(command/'VerifyCommand.lean')
    manifest=json.loads(gzip.decompress((command/'sources.json.gz').read_bytes()))
    bindings={};env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(upper)+':'+str(lower)}
    def collect(name):
        if name in bindings:return
        source=Path(*name.split('.')).with_suffix('.lean')
        f=upper/source if (upper/source).is_file() else lower/source
        row=manifest[name]
        assert digest(f)==row['sha256'],name
        for dep in row['direct']:collect(dep)
        bindings[name]=[row['sha256'],digest(f.with_suffix('.olean')),row['direct']]
    collect('VerifyCommand')
    attested=json.loads(gzip.decompress((command/'final-replay.json.gz').read_bytes()))['bindings']
    for name,(_,interface,imports) in bindings.items():
        assert attested[name]['facets']['.olean']==interface,name
        assert attested[name]['direct']=={dep:bindings[dep][1] for dep in imports},name
    files=read_json(here.parent/'results.json')['files']
    prior=read_json(here.parent/'admission.json')
    retained={r['original']:r for r in read_json(here.parent.parent/'retained/corpus.json')}
    subset=[f for f,a in zip(files,prior,strict=True) if f['sha']==a['file_sha256'] and a['ingress']=='eligible']
    assert len(subset)==len(retained)==10
    rows=[];elapsed={}
    with tempfile.TemporaryDirectory(prefix='joined-force-coverage-') as tmp:
        dest=Path(tmp)/'dest'
        for f in subset:
            src=Path(f['path'])
            assert digest(src)==f['sha'] and retained[f['sha']]['retained']=='accepted'
            native=f['commands']['027b']['sha'];cpp=f['commands']['upstream']['sha']
            assert native==cpp==retained[f['sha']]['output']
            sentinel=b'unpublished';dest.write_bytes(sentinel)
            t=time.monotonic()
            p=sp.run([sdk/'lean','--run',case_file,src,'$ORIGIN/../lib',dest],
                     cwd=upper,env=env,capture_output=True,text=True)
            elapsed[src.name]=round(time.monotonic()-t,3)
            assert digest(src)==f['sha']
            if p.returncode:
                assert dest.read_bytes()==sentinel and p.stderr.strip(),(src,p.stderr)
            else:
                assert digest(dest)==native and p.stdout.strip()==f'verified {dest.stat().st_size} published bytes'
            row=dict(name=src.name,path=str(src),source_sha256=f['sha'],normal_sha256=native,
                     upstream_sha256=cpp,exit=p.returncode,stdout=p.stdout.strip(),stderr=p.stderr.strip(),
                     destination_sha256=digest(dest),source_unchanged=True,sentinel_preserved=bool(p.returncode))
            rows.append(row)
            print(src.name,p.returncode,row['stderr'] or row['stdout'],elapsed[src.name],flush=True)
    reports={}
    for script,output in [('Stages','stages'),('SectionFrame','section-frame')]:
        reports[output]=sp.check_output([sdk/'lean','--run',here/(script+'.lean'),*(f['path'] for f in subset)],
                                         env=env,cwd=upper,text=True)
    assert all(digest(Path(f['path']))==f['sha'] for f in subset)
    return rows,elapsed,bindings,reports

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for flag in ['sdk','upper','lower']:parser.add_argument('--'+flag,required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args();rows,times,bindings,reports=run(*(p.resolve() for p in [args.sdk,args.upper,args.lower]))
    args.output.mkdir(exist_ok=True)
    for name,tsv in reports.items(): (args.output/(name+'.tsv')).write_text(tsv)
    for name,value in [('cases',rows),('elapsed-seconds',times)]:
        (args.output/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')
    (args.output/'sources-and-interfaces.json.gz').write_bytes(
        gzip.compress(json.dumps(bindings,sort_keys=True,separators=(',',':')).encode(),mtime=0))
