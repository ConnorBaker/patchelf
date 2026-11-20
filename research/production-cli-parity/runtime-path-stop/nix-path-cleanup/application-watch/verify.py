"""Build this research extension over a verified ba409658 product and reopen the source witness."""
import argparse,gzip,hashlib,json,os,subprocess
from pathlib import Path

home=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
for name in ('lean','project','original','work'):
    parser.add_argument('--'+name,required=True,type=Path)
a=parser.parse_args()
lean,project,original,work=(x.resolve() for x in (a.lean,a.project,a.original,a.work))
parent='ba409658e258ab1f15f7b4905f749b9c9407d891'
def git(*cmd,cwd=home):
    return subprocess.check_output(['git',*cmd],cwd=cwd)
assert git('rev-parse','HEAD',cwd=project).decode().strip()==parent
assert not git('diff','HEAD','--','.',cwd=project)
assert hashlib.sha256(original.read_bytes()).hexdigest()=='80f54a2fa48d3e82b4ef93416231721cdf0b329dc0227715792acd14ba8521fb'
work.mkdir()
obj=work/'lib'; obj.mkdir()
prod=project/'.lake/build/lib/lean'
for f in (prod/'Patchelf').rglob('*'):
    if f.is_file():
        dest=obj/f.relative_to(prod)
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.symlink_to(f)
env=dict(os.environ,PATH=str(lean.parent)+os.pathsep+os.environ['PATH'],
         LEAN_PATH=os.pathsep.join(map(str,[obj,prod,project/'.lake/packages/Cli/.lake/build/lib/lean'])))
def run(args,**kw):
    return subprocess.run(args,cwd=work,env=env,check=True,**kw)
source={}
for name,oid in json.loads((home/'prerequisites.json').read_text()).items():
    src=work/(name+'.lean')
    src.parent.mkdir(parents=True,exist_ok=True)
    body=(gzip.decompress((home/'records/SonameProjection.lean.gz').read_bytes()) if name=='SonameProjection'
          else git('cat-file','blob',oid))
    assert hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest()==oid
    src.write_bytes(body); source[name]=src
for f in (home/'src').glob('*.lean'):
    src=work/f.name; src.write_bytes(f.read_bytes()); source[src.stem]=src
order=['Proof','Apps','WatchChoice','WatchMain','WatchLaw','WatchTransport','Patchelf/Elf/ClassViewFrame',
       'Patchelf/Elf/ClassDynamicReadback','NoteMemoryView','MappedElection','Relocations','ProgramBacking',
       'AllocationBacking','SonameProjection','PathScalarRecords','StoredPathSource','StoredWatch','Witness',
       'WitnessMain','CleanupSink','FileOccurrence']
for name in order:
    dst=obj/(name+'.olean')
    assert not dst.exists()
    run([lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',dst,source[name]])
for name in ['WatchLaw','Witness','CleanupSink','FileOccurrence']:
    run([lean.with_name('leanchecker'),name])

def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
nodes={}
def graph(name,seen):
    if name in seen: return
    seen.add(name)
    src=source.get(name,project/(name+'.lean'))
    art=(obj if name in source else prod)/(name+'.olean')
    if name not in nodes:
        row=dict(source=sha(src),artifact=sha(art),physical=len(src.read_text().splitlines()),imports=[])
        nodes[name]=row
        direct=run([lean,'--deps',src],stdout=subprocess.PIPE,text=True).stdout.splitlines()
        for item in map(Path,direct):
            base=next((b for b in (obj,prod) if item.is_relative_to(b)),None)
            if base:
                row['imports'].append(str(item.relative_to(base).with_suffix('')))
    for dep in nodes[name]['imports']:graph(dep,seen)
cost={}
for root in ['WatchChoice','WatchLaw','WatchMain','StoredWatch','Witness','WitnessMain','CleanupSink','FileOccurrence']:
    seen=set();graph(root,seen)
    cost[root]=[len(seen),sum(nodes[n]['physical'] for n in seen),sum(len(nodes[n]['imports']) for n in seen)]
(work/'catalogue.json').write_text(json.dumps(dict(parent=parent,roots=cost,nodes=nodes),sort_keys=True,indent=2)+'\n')
run([lean,'--run',source['WitnessMain'],original,'466','32','7'])
result=subprocess.run([lean,'--run',source['WitnessMain'],original,'130856','8','7'],env=env,cwd=work,capture_output=True)
assert result.returncode and b'watch intersects assignment' in result.stderr
dest=work/'protected.so'
run([lean,'--run',source['WatchMain'],original,dest,'$ORIGIN/new','466,32'])
assert sha(dest)=='86b58f5278b68b6232645747c4246819af7e61932e4fe99626528afe9ba35453'
print('Protected output SHA256',sha(dest))
