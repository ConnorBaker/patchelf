"""Compile the frozen ordinary proof sources on the authenticated native product lower."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp

HERE=Path(__file__).resolve().parent
ORDINARY=next(p for p in HERE.parents if p.name=='ordinary')
PIN='86f63c64f'
def sha(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def read(p):return json.loads(gzip.decompress(p.read_bytes()))
def main():
    a=argparse.ArgumentParser(description=__doc__)
    for opt in ('sdk','product','work','report','native_ledger'):a.add_argument('--'+opt,type=Path,required=True)
    x=a.parse_args();sdk=x.sdk.resolve();prod=x.product.resolve();w=x.work.resolve();w.mkdir(exist_ok=True)
    cli=prod/'.lake/packages/Cli';lib=prod/'.lake/build/lib/lean';clib=cli/'.lake/build/lib/lean'
    env=os.environ|dict(LEAN_PATH=os.pathsep.join(map(str,[w,clib,lib])),PATH=str(sdk)+':'+os.environ['PATH'])
    def cmd(*argv):
        r=sp.run(argv,cwd=w,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
        if r.returncode:raise RuntimeError(f'{argv}\n{r.stdout}')
        return r.stdout.strip()
    version=cmd(sdk/'lean','--version')
    assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in version
    roster=read(ORDINARY/'command/sources.json.gz')
    baseline=read(ORDINARY/'coverage/fallback-concision/ordinary-proof/bindings.json.gz')['bindings']
    paths={};tiers={};research=[]
    for n,r in roster.items():
        rel=Path(*n.split('.')).with_suffix('.lean')
        if r['from']=='product':
            p=prod/rel; expected=sp.check_output(['git','show',f'{PIN}:lean/{rel}'],cwd=prod)
            assert p.read_bytes()==expected,n
            tiers[n]=lib
        elif r['from']=='cli':
            p=cli/rel;tiers[n]=clib;assert sha(p)==r['sha256'],n
        else:
            p=w/rel;p.parent.mkdir(parents=True,exist_ok=True);tiers[n]=w;research.append(n)
            p.write_bytes((ORDINARY/'command'/rel).read_bytes() if r['from']=='here' else r['text'].encode())
            assert sha(p)==r['sha256'],n
        paths[n]=p
    for patch in [ORDINARY/'validity/nobits/reader-support.patch',ORDINARY/'coverage/fallback-proof/construction-source.patch',HERE/'size-frame.patch']:
        cmd('patch','--batch','-p1','-i',patch)
    diff={n for n,p in paths.items() if sha(p)!=baseline[n]['source']}
    assert diff=={'ObjectPayloadSupport','Patchelf.Elf.ClassObjects'},diff
    result={}
    def build(n):
        p=paths[n];rel=Path(*n.split('.'));base=tiers[n]/rel
        depnames=roster[n]['direct'];deps={}
        for f in map(Path,cmd(sdk/'lean','--deps',p).splitlines()):
            tier=next((b for b in (w,clib,lib) if f.is_relative_to(b)),None)
            if tier is None:
                assert f.resolve().is_relative_to(sdk.parent/'lib/lean'),f
                continue
            d='.'.join(f.relative_to(tier).with_suffix('').parts);deps[d]=sha(f)
        assert deps=={d:result[d]['facets']['.olean'] for d in depnames},n
        if n in research:
            log=cmd(sdk/'lean','--root='+str(w),'-DwarningAsError=true','-o',base.with_suffix('.olean'),p)
            assert 'warning:' not in log,n
        facets={e:sha(base.with_suffix(e)) for e in ['.olean','.olean.private','.olean.server','.ir'] if base.with_suffix(e).is_file()}
        assert '.olean' in facets,n
        return n,dict(source=sha(p),facets=facets,direct=deps)
    graph=TopologicalSorter({n:r['direct'] for n,r in roster.items()});graph.prepare()
    with ThreadPoolExecutor(max_workers=4) as pool:
        while graph.is_active():
            ready=graph.get_ready()
            for n,b in pool.map(build,ready):result[n]=b;graph.done(n)
    native=read(x.native_ledger)['modules']
    for n in set(native).intersection(result):
        r=result[n];b=native[n]
        assert r['source']==b['sourceSHA'] and r['facets']==b['facets'] and set(r['direct'])==set(b['direct']),n
    for leaf in ('OriginalFamily','VerifyCommand'):cmd(sdk/'leanchecker',leaf)
    x.report.write_bytes(gzip.compress(json.dumps(dict(product=cmd('git','-C',prod,'rev-parse',PIN),version=version,
        freshResearch=len(research),bindings=result,kernels=['OriginalFamily','VerifyCommand']),sort_keys=True).encode(),mtime=0))
if __name__=='__main__':main()
