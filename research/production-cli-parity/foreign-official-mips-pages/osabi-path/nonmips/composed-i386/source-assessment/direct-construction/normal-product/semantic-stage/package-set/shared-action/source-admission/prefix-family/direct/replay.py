"""Rebuild the new upper proofs. Optional 0834 parent adds the full public discriminator."""
import argparse, graphlib, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path
parser=argparse.ArgumentParser()
for k in ('repo','upstream','sdk-bin'):parser.add_argument('--'+k,type=Path,required=True)
parser.add_argument('--parent',type=Path,help='Complete verified 0834 public prefix; enables the 12 public discriminators')
a=parser.parse_args()
here=Path(__file__).resolve().parent
manifest=json.loads(gzip.decompress((here/'manifest.json.gz').read_bytes()))
prior=json.loads((here.parent/'bound.json').read_bytes())['extra']
authority='11818edcc76855af4f7f72be2ea5397d572b8d7f:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/bindings.json.gz'
def git(repo,ref):return subprocess.check_output(['git','-C',repo.resolve(),'show',ref])
base=json.loads(gzip.decompress(git(a.repo,authority)))
data=base|prior|manifest['fresh']
nodes=set()
def visit(n):
    if n not in nodes:
        nodes.add(n)
        for d in data[n]['direct']:visit(d)
visit('WidthCases')
if a.parent:visit('NextCases')
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    temp=Path(tmp);w=temp/'lean';w.mkdir()
    env=dict(os.environ,LEAN_PATH=str(w),PATH=str(a.sdk_bin.resolve())+':'+os.environ['PATH'],PREFIX_INPUT=str(w/'source.elf'))
    def run(*c):return subprocess.check_output(c,cwd=w,env=env,text=True).splitlines()
    (temp/'version').write_bytes(git(a.repo,'0834265e405e6e8a8ccaab78c8fdb642c58a1a6c:version'))
    (w/'source.elf').write_bytes(git(a.upstream,'2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
    for n in graphlib.TopologicalSorter({k:data[k]['direct'].keys() for k in nodes}).static_order():
        r=data[n];stem=Path(*n.split('.'));s=stem.with_suffix('.lean');obj=stem.with_suffix('.olean')
        (w/s).parent.mkdir(parents=True,exist_ok=True)
        if n in base and a.parent:
            shutil.copyfile(a.parent/s,w/s)
            for ex,h in {'.olean':r['artifact'],**r['facets']}.items():
                f=stem.with_suffix(ex);shutil.copyfile(a.parent/f,w/f);assert sha(w/f)==h,(n,ex)
        elif n in base:
            (w/s).write_bytes(git(a.repo,'0834265e405e6e8a8ccaab78c8fdb642c58a1a6c:lean/'+s.as_posix()))
        else:
            source=here if n in manifest['fresh'] else (here.parent.parent if n=='Gap' else here.parent)
            shutil.copyfile(source/s,w/s)
        assert sha(w/s)==r['source'],n
        deps={'.'.join(f.relative_to(w).with_suffix('').parts):sha(f) for f in map(Path,run('lean','--deps',s)) if f.is_relative_to(w)}
        assert deps==r['direct'],(n,deps)
        if n in ('WidthCases','NextCases'):continue
        if not (n in base and a.parent):
            run('lean','-s','131072','-DwarningAsError=true','-o',obj,s)
            assert sha(w/obj)==r['artifact'],n
            for ex,h in r.get('facets',{}).items():assert sha(w/stem.with_suffix(ex))==h,(n,ex)
    run('leanchecker','DirectCertificate')
    for name,log in [('WidthCases','width')]+([('NextCases','next-cases')] if a.parent else []):
        assert run('lean','-DwarningAsError=true',name+'.lean')==(here/(log+'.log')).read_text().splitlines(),name
    print(f'Verified {len(nodes)} source records including drivers, direct imports, fixed-width rights and controls.')
