"""Rebuild the bounded cache research reverse on a restored 87a public import root."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ['repo','sdk','imports']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent;sdk=a.sdk.resolve();tier=a.imports.resolve()
git=lambda r:subprocess.check_output(['git','-C',a.repo,'show',r])
outer='research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/ordinary-cache-source-c326/'
previous='136e67532dbf7016501184dea50d4aa0ea57733e:'+outer+'selected-cf186/'
peer='2b0a83e56e60b63847ae97693d290e2fae651e00:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-87a36c086/bindings.json.gz'
read=lambda b:json.loads(gzip.decompress(b))
old=read(git(previous+'selected.json.gz'));b=read(git(peer));sources=read(git('200d089c4a6f3ad881f596f46809282bac086af3:'+outer+'sources.json.gz'))
expected=read((here/'bindings.json.gz').read_bytes());actions=json.loads((here/'actions.json').read_text())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='selected-cache-reverse-')as temp:
    t=Path(temp);d=t/'new';w=d/'lib';oldroot=t/'lib';shared=d/'shared';root=tier
    for folder in [w,shared,oldroot]:folder.mkdir(parents=True,exist_ok=True)
    (t/'selected.json.gz').write_bytes(git(previous+'selected.json.gz'))
    lower={}
    for k,r in expected.items():
        packaged=k.startswith(('Patchelf.','Cli.'))
        if not packaged:
            (oldroot/(k+'.lean')).write_text(sources[k])
            if actions[k]!='shared 87a compiler':continue
        row=b[k];st=Path(*k.split('.'));dest=(w if packaged else shared)/st;dest.parent.mkdir(parents=True,exist_ok=True)
        digests={'.lean':row['source'],'.olean':row['artifact'],**row['facets']}
        for ext,h in digests.items():
            src=(root/st).with_suffix(ext);out=dest.with_suffix(ext);assert sha(src)==h
            try:os.link(src.resolve(),out)
            except OSError:shutil.copyfile(src,out)
        if packaged:lower[k]=dict(digests=digests,direct=row['direct'])
        else:dest.with_suffix('.check').write_text(json.dumps([row['source'],row['direct']]))
    before=(oldroot/'FilePrefix.lean').read_text();where='  dsimp only\n'
    assert before.count(where)==1
    (d/'FilePrefix.lean').write_text(before.replace(where,where+'  simp only [foreign]\n'))
    (d/'lower.json.gz').write_bytes(gzip.compress(json.dumps(lower).encode(),mtime=0))
    subprocess.run([sys.executable,here/'reverse.py',d,sdk],check=True)
    assert read((d/'bindings.json.gz').read_bytes())==expected
    assert json.loads((d/'actions.json').read_text())==actions
