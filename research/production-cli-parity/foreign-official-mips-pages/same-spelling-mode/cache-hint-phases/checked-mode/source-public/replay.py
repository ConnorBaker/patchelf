"""Compile the complete source extension of the immutable checked-mode replay."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

p=argparse.ArgumentParser()
for arg in ['repo','sdk','base']:
    p.add_argument('--'+arg,type=Path,required=True)
p.add_argument('--common-src',type=Path,help='optional verified source directory of shared mode proof leaves')
p.add_argument('--cases',type=Path,help='prepared checked-mode data including convert.new.result')
p.add_argument('--once',action='store_true',help='also bind the source-sharing stage and join')
p.add_argument('--literal',action='store_true',help='also rebind the literal argv and fresh observations')
p.add_argument('--literal-src',type=Path,help='optional exact parser/ingress source directory')
a=p.parse_args()
q=Path(__file__).resolve().parent
graph=json.loads(gzip.decompress((q/'ledger.json.gz').read_bytes()))
lower=json.loads(gzip.decompress((q.parent/'ledger.json.gz').read_bytes()))
routes=json.loads((q/'routes.json').read_text())
digest=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp)
    subprocess.run(['python3',q.parent/'replay.py','--repo',a.repo,'--base',a.base,'--sdk',a.sdk,'--keep',w],check=True)
    src=w/'src'
    lib=w/'lib'
    env={**os.environ,'LEAN_PATH':str(lib),'PATH':str(a.sdk)+':'+os.environ['PATH']}
    seen=set()
    def build(n):
        if n in seen:return
        r=graph[n]
        for dep,h in r['direct'].items():
            build(dep)
            assert graph[dep]['facets']['.olean']==h,(n,dep)
        rel=Path(*n.split('.'))
        o=lib/rel.with_suffix('.olean')
        if n in lower:
            assert lower[n]==r,n
        else:
            s=src/rel.with_suffix('.lean')
            if n in routes:
                blob=routes[n]['blob']
                z=subprocess.run(['git','-C',a.repo,'cat-file','blob',blob],capture_output=True)
                if z.returncode:
                    assert a.common_src,(n,blob)
                    s.write_bytes((a.common_src/s.name).read_bytes())
                else:s.write_bytes(z.stdout)
            else:s.write_bytes((q/s.name).read_bytes())
            assert digest(s)==r['source'],n
            subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',o,s.relative_to(src)],env=env,cwd=src,check=True)
            deps={}
            for path in subprocess.check_output([a.sdk/'lean','--deps',s.relative_to(src)],env=env,cwd=src,text=True).splitlines():
                d=Path(path)
                if d.is_relative_to(lib):deps['.'.join(d.relative_to(lib).with_suffix('').parts)]=digest(d)
            assert deps==r['direct'],n
        for suffix,h in r['facets'].items():assert digest(o.with_suffix(suffix))==h,(n,suffix)
        seen.add(n)
    for n in ['CacheWrite','Patchelf.Main']:build(n)
    subprocess.run([a.sdk/'leanchecker','CacheWrite'],env=env,check=True)
    if a.cases:
        env['ELF_CASES']=':'.join(str(a.cases/n) for n in ('prepared-cache','convert.new.result','archived','independent','stale','exact','edited-gnu'))
        result=subprocess.check_output([a.sdk/'lean','-DwarningAsError=true',q/'WriteCases.lean'],env=env)
        assert result==(q/'certified.log').read_bytes()
        for f,expected in [('prepared-cache.offer29','convert.new.result'),('convert.new.result.offer15','prepared-cache')]:
            assert (a.cases/f).read_bytes()==(a.cases/expected).read_bytes(),f
    if a.literal:
        literal=q/'literal'
        extra=json.loads((literal/'extension.json').read_text())['records']
        for n,rec in extra.items():
            f=src/(n+'.lean')
            if 'blob' in rec:
                z=subprocess.run(['git','-C',a.repo,'cat-file','blob',rec['blob']],capture_output=True)
                if z.returncode:
                    assert a.literal_src,(n,rec['blob'])
                    f.write_bytes((a.literal_src/f.name).read_bytes())
                else:f.write_bytes(z.stdout)
            else:f.write_bytes((literal/f.name).read_bytes())
            assert digest(f)==rec['source']
            o=lib/(n+'.olean')
            subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',o,f.name],cwd=src,env=env,check=True)
            assert digest(o)==rec['facets']['.olean']
            ds=[Path(v) for v in subprocess.check_output([a.sdk/'lean','--deps',f.name],cwd=src,env=env,text=True).splitlines()]
            assert {'.'.join(v.relative_to(lib).with_suffix('').parts):digest(v) for v in ds if v.is_relative_to(lib)}==rec['direct']
        subprocess.run([a.sdk/'leanchecker','CacheLiteral'],env=env,check=True)
    if a.once:
        shared=q/'once'
        summary=json.loads((shared/'costs.json').read_text())
        for n,parents in [('Once',['CacheStage']),('OncePublic',['Once','CacheWrite'])]:
            f=src/(n+'.lean')
            f.write_bytes((shared/f.name).read_bytes())
            o=lib/(n+'.olean')
            assert digest(f)==summary['leaves'][n]['source']
            subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',o,f.name],cwd=src,env=env,check=True)
            assert digest(o)==summary['leaves'][n]['olean'],n
            ds=[Path(v) for v in subprocess.check_output([a.sdk/'lean','--deps',f.name],cwd=src,env=env,text=True).splitlines()]
            assert {v.relative_to(lib).stem for v in ds if v.is_relative_to(lib)}==set(parents)
        subprocess.run([a.sdk/'leanchecker','OncePublic'],env=env,check=True)
        if a.cases:
            env['ELF_CASE_ROOT']=str(a.cases)
            env['ELF_CASE_OUTPUT']=str(w)
            trace=subprocess.check_output([a.sdk/'lean','-DwarningAsError=true',shared/'Count.lean'],env=env,stderr=subprocess.STDOUT)
            assert trace==(shared/'counts.log').read_bytes()
            for left in w.glob('test-*-false'):
                right=w/(left.name[:-5]+'true')
                assert left.read_bytes()==right.read_bytes(),left
    print(len(seen),'bound modules, actual CacheWrite kernel passed')
