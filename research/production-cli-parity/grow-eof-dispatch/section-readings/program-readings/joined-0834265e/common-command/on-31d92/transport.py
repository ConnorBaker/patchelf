"""Verify the baseline external graph and join it to the measured normal 31d92 product."""
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path
import argparse, gzip, hashlib, json, os, subprocess, sys, tempfile

base='2fdd9b709f83a4ebfb5b0c58d5dcd860d3287cd5'
packet='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c326/'
revision='31d92f8f1bf5b4beed9c188e993aeba9688fe685'
parser=argparse.ArgumentParser(description=__doc__)
for option in ['repo','normal-lean','normal-bindings','sdk-bin','output']:
    parser.add_argument('--'+option,type=Path,required=True)
args=parser.parse_args()
repo,lean,receipt,sdk,out=map(Path.resolve,[args.repo,args.normal_lean,args.normal_bindings,args.sdk_bin,args.output])
out.mkdir(exist_ok=True)
def git(*cmd):
    return subprocess.check_output(['git','-C',repo,*cmd])
def digest(blob):
    return hashlib.sha256(blob).hexdigest()
def sha(path):
    return digest(path.read_bytes())
previous=json.loads(gzip.decompress(git('show',base+':'+packet+'bindings.json.gz')))
native=json.load(gzip.open(receipt))
assert native['revision']==revision and len(native['roots'])==156
roots=[lean/'.lake/build/lib/lean',lean/'.lake/packages/Cli/.lake/build/lib/lean']
environment=dict(os.environ,PATH=str(sdk)+os.pathsep+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,roots)))
def normal(k):
    stem=Path(*k.split('.'))
    ext=k.startswith('Cli.')
    source=(lean/'.lake/packages/Cli' if ext else lean)/stem.with_suffix('.lean')
    art=(roots[1] if ext else roots[0])/stem.with_suffix('.olean')
    assert sha(art)==native['roots'][k],k
    original=(subprocess.check_output(['git','-C',lean/'.lake/packages/Cli','show',native['cli']+':'+str(stem.with_suffix('.lean'))])
              if ext else git('show',revision+':lean/'+str(stem.with_suffix('.lean'))))
    assert source.read_bytes()==original,k
    dependencies={}
    for row in subprocess.check_output([sdk/'lean','--deps',source],cwd=lean,env=environment,text=True).splitlines():
        path=Path(row)
        for root in roots:
            if path.is_relative_to(root):
                name='.'.join(path.relative_to(root).with_suffix('').parts)
                dependencies[name]=sha(path)
    assert dependencies.keys()==previous[k]['direct'].keys(),k
    facets={}
    for ex in ['.ir','.olean.private','.olean.server']:
        f=art.with_suffix(ex)
        if f.is_file():
            h=sha(f);facets[ex]=h
            if str(f.relative_to(lean)) in native['artifacts']:assert native['artifacts'][str(f.relative_to(lean))]==h,k
    lines=original.decode().splitlines()
    return k,dict(source=digest(original),artifact=sha(art),direct=dependencies,facets=facets,physical=len(lines),nonblank=sum(bool(x.strip())for x in lines))
with ThreadPoolExecutor(max_workers=4)as pool:
    normal_rows=dict(pool.map(normal,native['roots']))
assert all(row['facets'].keys()==previous[k]['facets'].keys() for k,row in normal_rows.items())
external=set(previous)-normal_rows.keys()
rows=previous|normal_rows
@cache
def ancestors(k):
    return frozenset([k]).union(*(ancestors(dep) for dep in rows[k]['direct']))
for k,row in rows.items():
    assert all(rows[p]['artifact']==h for p,h in row['direct'].items()),k
    if k in normal_rows:assert ancestors(k)-{k}==native['setups'][k]['imports'].keys(),k
affected=sorted(k for k in rows if 'Patchelf.Elf.ByteRoundtrip' in ancestors(k))
assert len(affected)==7 and not external.intersection(affected),affected
with tempfile.TemporaryDirectory(prefix='check-public-sources-')as t:
    t=Path(t);script=t/'sources.py';script.write_bytes(git('show',base+':'+packet+'sources.py'))
    subprocess.run([sys.executable,script,repo,t],check=True)
    for k in external:assert sha(t/'joined'/(k+'.lean'))==previous[k]['source'],k
def bound_inputs(records,k):
    data={name:records[name] for name in sorted(ancestors(k))}
    return digest(json.dumps(data,sort_keys=True,separators=(',',':')).encode())
transport={}
for k in sorted(external):
    signature=bound_inputs(rows,k)
    assert signature==bound_inputs(previous,k),k
    transport[k]=dict(modules=len(ancestors(k)),recursivelyBoundSHA256=signature)
counts={}
for kset in [('Patchelf',),('Patchelf.Main',),('ThreeCommands',),('Patchelf','ThreeCommands'),('Patchelf','ThreeCommands','PublicWidthCases','CrossedCases')]:
    c=set().union(*(ancestors(k) for k in kset))
    counts['+'.join(kset)]=[len(c),sum(rows[k]['physical']for k in c),sum(rows[k]['nonblank']for k in c),sum(len(rows[k]['direct'])for k in c)]
result=dict(revision=revision,normalSHA256=native['native'],priorPublic=base,affected=affected,counts=counts,joinedEdges=sum(len(r['direct'])for r in rows.values()),normalEdges=sum(len(r['direct'])for r in normal_rows.values()),normalFilesMeasured=sum(2+len(r['facets'])for r in normal_rows.values()),externalSourceFilesRehashed=len(external),externalKernelCertificatesTransported=len(external),fullRecordsChanged=sorted(k for k in rows if rows[k]!=previous[k]),publicInterfaceChanges=sorted(k for k,r in rows.items() if r['artifact']!=previous[k]['artifact']),transport=transport)
(out/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
(out/'transport.json.gz').write_bytes(gzip.compress(json.dumps(result,sort_keys=True).encode(),mtime=0))
print(json.dumps({k:v for k,v in result.items() if k!='transport'},indent=2))
