#!/usr/bin/env python3
"""Re-elaborate only this eight-leaf comparison over the pinned plain-public parent."""
import argparse,gzip,hashlib,json,os,pathlib,shutil,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument('--sdk',required=True);p.add_argument('--manifest',required=True)
p.add_argument('--source-prefix',action='append',required=True);p.add_argument('--lib-prefix',action='append',required=True)
a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
op=gzip.open if a.manifest.endswith('.gz') else open
with op(a.manifest,'rt') as f: ledger=json.load(f)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def resolve(roots,m,suffix):
    rel=pathlib.Path(m.replace('.','/')+suffix)
    return next(pathlib.Path(r)/rel for r in roots if (pathlib.Path(r)/rel).is_file())
for m,r in ledger.items():
    assert digest(resolve(a.source_prefix,m,'.lean'))==r['source'],m
    assert digest(resolve(a.lib_prefix,m,'.olean'))==r['olean'],m
    for d,h in r['direct'].items():assert ledger[d]['olean']==h,(m,d)
sdk=pathlib.Path(a.sdk);env=os.environ.copy();env['PATH']=str(sdk)+os.pathsep+env.get('PATH','')
with tempfile.TemporaryDirectory(prefix='projected-before-') as tmp:
    t=pathlib.Path(tmp)
    for branch in ['old','new']:
        d=t/branch;d.mkdir()
        env['LEAN_PATH']=os.pathsep.join([str(d)]+a.lib_prefix)
        names=['OldBefore','OldPair'] if branch=='old' else ['CacheModePair','OldBefore','BeforeKeys','BeforeInclusion','OldPair','PairInclusion']
        files=[here/'source'/(n+'.lean') for n in names]
        if branch=='old':files += sorted((here/'baseline').glob('*.lean'))
        for src in files:
            shutil.copy2(src,d/src.name)
            subprocess.run([str(sdk/'lean'),'-DwarningAsError=true','-o',src.stem+'.olean',src.name],cwd=d,env=env,check=True)
            subprocess.run([str(sdk/'leanchecker'),src.stem],cwd=d,env=env,check=True)
print('verified parent bindings; both baseline identities and candidate implication kernel PASS; scratch retired')
