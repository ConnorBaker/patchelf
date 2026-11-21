"""Verify the actual source-bound standalone consumer on a warm combined public prefix."""
import argparse, concurrent.futures, gzip, hashlib, io, json, os, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path
q=Path(__file__).resolve().parent
previous=q.parent
k=previous.parent
a=argparse.ArgumentParser()
for n in ['repo','sdk','donor']:a.add_argument('--'+n,required=True,type=lambda s:Path(s).resolve())
a.add_argument('--seal',action='store_true',help=argparse.SUPPRESS);a=a.parse_args()
pin='42bfde9a0ee214e415107ce7b4c00a8011b51130'
env={**os.environ,'PATH':str(a.sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(a.donor),'PYTHONDONTWRITEBYTECODE':'1'}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(args,d,env=env):return subprocess.check_output(args,cwd=d,env=env,stderr=subprocess.STDOUT,text=True)
def js(f):return json.load(gzip.open(f))
def git(rev,file):return subprocess.check_output(['git','-C',a.repo,'show',rev+':'+str(file)])
def file(n):return Path(*n.split('.')).with_suffix('.lean')
def one(n):
    f=file(n);src=a.donor/f;output=run([a.sdk/'lean','--deps',f],a.donor)
    direct={}
    for line in output.splitlines():
        p=Path(line)
        if p.is_relative_to(a.donor):
            direct['.'.join(p.relative_to(a.donor).with_suffix('').parts)]=sha(p)
    suffixes=['.lean','.olean','.ir','.olean.private','.olean.server']
    variants={x:sha(src.with_suffix(x)) for x in suffixes if src.with_suffix(x).is_file()}
    lines=src.read_bytes().splitlines()
    return n,dict(source=sha(src),artifact=variants['.olean'],facets=variants,direct=direct,physical=len(lines),nonblank=sum(bool(l.strip())for l in lines))
def verify_n(p):
    if p.startswith('Patchelf.'):
        try:raw=git(pin,'lean/'+str(file(p)))
        except subprocess.CalledProcessError:
            raw=(previous/'aux'/file(p)).read_bytes()
        assert raw==(a.donor/file(p)).read_bytes(),p
def write(f,row):f.write_bytes(gzip.compress(json.dumps(row,sort_keys=True).encode(),mtime=0))
def closure(rs,start):
    retained=set();pending={start}
    while pending:
        m=pending.pop();retained.add(m);pending |=set(rs[m]['direct'])-retained
    return {k:v for k,v in rs.items() if k in retained}
prior=js(previous/'public-bound.gz')
records={};todo={'StandaloneProvider'}
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
    while todo:
        records.update(ex.map(one,todo));todo={m for v in records.values()for m in v['direct']}-records.keys()
    for n,v in records.items():
        if n.startswith('Patchelf.') and n not in ('Patchelf.Elf.ClassViewFrame','Patchelf.Elf.ClassDynamicReadback'):verify_n(n)
        if n in ('Patchelf.Elf.ClassViewFrame','Patchelf.Elf.ClassDynamicReadback'):
            assert (a.donor/file(n)).read_bytes()==(previous/'aux'/file(n)).read_bytes()
        for child,h in v['direct'].items():assert records[child]['artifact']==h,(n,child)
whole=json.loads(gzip.decompress(git('ad16a8530ac99abcb1904ddde496ad2719ddf1be',
    k.relative_to(a.repo)/'source-public/integrated-42bf/bindings.json.gz')))
for n,row in records.items():
    official=whole[n]
    assert (row['source'],row['artifact'],row['direct'])==(official['source'],official['artifact'],official['deps']),n
derived=closure(records,'Patchelf.Main')
def cost(x):return [len(x),sum(v['physical'] for v in x.values()),sum(v['nonblank'] for v in x.values()),sum(len(v['direct']) for v in x.values())]
summary={'old':cost(prior),'new':cost(records),'normal':cost(derived),'changedSources':sorted(n for n in records if n not in prior or records[n]['source']!=prior[n]['source']),'removedSources':sorted(prior.keys()-records.keys())}
if a.seal:
    write(q/'bindings.json.gz',records);(q/'cost.json').write_text(json.dumps(summary,indent=2)+'\n')
else:
    assert records==js(q/'bindings.json.gz');assert summary==json.loads((q/'cost.json').read_text())
print('cost',summary,flush=True)
run([a.sdk/'leanchecker','StandaloneProvider'],a.donor)
with tempfile.TemporaryDirectory(prefix='provider42-') as temp:
    d=Path(temp);wk=d/'grid/area';cases=wk/'cases';cases.mkdir(parents=True)
    archive=git('6b28846048289650190e9687cf5dd21d389a93d5',k.relative_to(a.repo)/'fixtures.tar.gz')
    with tarfile.open(fileobj=io.BytesIO(archive)) as t:t.extractall(cases,filter='data')
    shutil.copy(cases/'6ffffefc.linked',d/'original')
    checks=[(previous/'Reopen.lean',q/'reopen.log'),(previous/'Original.lean',previous/'decisions'),(q/'Reissue.lean',q/'twice.log'),(q/'Reads.lean',q/'reads.log')]
    for src,result in checks:
        text=run([a.sdk/'lean','-DwarningAsError=true',src],d)
        assert text==result.read_text(),(src,text)
    for name,h in json.loads((previous/'files.json').read_text()).items():assert sha(d/name)==h,name
    shutil.copy(k/'grid.py',wk);run([sys.executable,wk/'grid.py'],wk)
    (d/'combined').symlink_to(a.donor)
    matrix=(previous/'matrices.py').read_text().replace("for e in ['base','next']","for e in ['combined']").split('for n in [51,22]:\n old=')[0]
    (d/'matrix.py').write_text(matrix);run([sys.executable,d/'matrix.py',k],d,{**env,'LEAN_SDK_BIN':str(a.sdk)})
    results=json.loads((d/'matrices.json').read_text());ref=js(previous/'matrices.json.gz')
    for n in (51,22):assert results['combined'+str(n)]==ref['next'+str(n)]
print('Verified complete compiled standalone source root, six fresh Main readbacks and reissues, original-to-public exact output, and 73 historical regular/raw controls.')
