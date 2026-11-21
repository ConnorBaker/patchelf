"""Rebuild only the actual reverse of Flags on an independently bound 67eb Main."""
import argparse, errno, gzip, hashlib, json, os, shutil, subprocess
from pathlib import Path

here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
for a in ('sdk','product','prior','work'):ap.add_argument('--'+a,type=Path,required=True)
ap.add_argument('--source',type=Path)
ap.add_argument('--receipt',type=Path)
a=ap.parse_args()
sdk,product,work=a.sdk.resolve(),a.product.resolve(),a.work.resolve()
graph=json.loads(gzip.decompress(a.prior.read_bytes()))
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
expected=json.loads((here/'census.json').read_text())
assert sha(a.prior)==expected['parentMainLedger']
assert len(graph)==107 and 'Patchelf.Main' in graph
work.mkdir(exist_ok=True)
assert not any(work.iterdir())
out=work/'lean';out.mkdir()
(work/'version').write_bytes(subprocess.check_output(['git','-C',here,'show',expected['parent']+':version']))
env=dict(os.environ,LEAN_PATH=str(out),PATH=str(sdk/'bin')+':'+os.environ['PATH'])
def lean(*args):return subprocess.check_output([sdk/'bin/lean',*args],cwd=out,env=env,text=True)
assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in lean('--version')
remaining=dict(graph)
nodes={};changed=set()
while remaining:
    ready=[n for n,v in remaining.items() if v['direct'].keys()<=nodes.keys()]
    assert ready
    for n in ready:
        row=remaining.pop(n); rel=Path(n.replace('.','/'))
        src=rel.with_suffix('.lean');obj=rel.with_suffix('.olean')
        assert sha(product/src)==row['source'] and sha(product/obj)==row['artifact']
        (out/src).parent.mkdir(exist_ok=True,parents=True)
        if n=='Patchelf.CLI.Flags':
            if a.source:shutil.copyfile(a.source,out/src)
            else:(out/src).write_bytes(subprocess.check_output(['git','-C',here,'show',expected['product']+':lean/'+str(src)]))
            assert sha(out/src)==expected['candidateFlagsSource']
            changed.add(n)
        else:shutil.copyfile(product/src,out/src)
        if row['direct'].keys() & changed:changed.add(n)
        if n in changed:
            lean('-DwarningAsError=true','-o',obj,src)
        else:
            for ext in ['.olean','.ir','.olean.server','.olean.private']:
                f=rel.with_suffix(ext)
                if (product/f).is_file():
                    try:os.link(product/f,out/f)
                    except OSError as e:
                        if e.errno!=errno.EXDEV:raise
                        shutil.copyfile(product/f,out/f)
        deps={}
        for line in lean('--deps',src).splitlines():
            f=Path(line)
            if f.is_relative_to(sdk):continue
            k='.'.join(f.relative_to(out).with_suffix('').parts);deps[k]=sha(f)
        assert deps=={k:nodes[k]['artifact'] for k in row['direct']},n
        facets={s:sha(out/rel.with_suffix(s)) for s in ['.ir','.olean.server','.olean.private'] if (out/rel.with_suffix(s)).exists()}
        data=(out/src).read_bytes()
        nodes[n]=dict(source=sha(out/src),artifact=sha(out/obj),direct=deps,facets=facets,physical=len(data.splitlines()),nonblank=sum(bool(l.strip()) for l in data.splitlines()))
for n in ['Patchelf.Main','Header']:
    if n=='Header':
        shutil.copyfile(here/'Header.lean',out/'Header.lean')
        lean('-DwarningAsError=true','-o','Header.olean','Header.lean')
    subprocess.run([sdk/'bin/leanchecker',n],cwd=out,env=env,check=True)
assert changed=={'Patchelf.CLI.Flags','Patchelf.Main'},changed
receipt=gzip.compress((json.dumps(nodes,sort_keys=True)+'\n').encode(),mtime=0)
assert receipt==(here/'bindings.json.gz').read_bytes()
assert sha(out/'Header.olean')==expected['headerOlean']
if a.receipt:a.receipt.write_bytes(receipt)
print('actual Main',len(nodes),'modules,',sum(len(v['direct']) for v in nodes.values()),'edges,',sum(v['physical'] for v in nodes.values()),'physical lines,',sum(v['nonblank'] for v in nodes.values()),'nonblank')
