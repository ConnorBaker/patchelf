import hashlib,json,os,subprocess as s,shutil,sys,time,gzip
from pathlib import Path
d=Path(__file__).resolve().parent;r=Path.home()/'Packages/patchelf-lean-rebased';p=d/'product/lean';sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin';pinned='7802da01beb530bf051ab657443f9cd9bc3e1a29'
def git(*a):return s.check_output(['git','-C',r,*a])
def sha(b):return hashlib.sha256(b).hexdigest()
head=sys.argv[1];base='92d3438f49baacc790ba956b413263961a70aa20';assert git('rev-parse',head).decode().strip()==head
s.run(['git','-C',r,'merge-base','--is-ancestor','f64a5ad6781a5122084a318633b1fcadc381ebc5',head],check=True)
oldpath=next(r.glob('research/**/normal-native-92d3438f4/source.json'));old=json.loads(next(r.glob('research/**/normal-native-7a42dc63f/source.json')).read_bytes())
assert sha((sdk/'lake').read_bytes())==old['sdk']['lakeSHA'] and sha((sdk/'lean').read_bytes())==old['sdk']['leanSHA']
root=d/'product';root.mkdir()
data=git('archive',head,'lean','version');s.run(['tar','-xf','-','-C',root],input=data,check=True)
conf={f:sha((root/f).read_bytes()) for f in old['configHashesBeforeFirstBuild']};assert conf==old['configHashesBeforeFirstBuild']
(p/'.lake/packages').mkdir(parents=True);up=r/'lean/.lake/packages/Cli';assert s.check_output(['git','-C',up,'rev-parse','HEAD'],text=True).strip()==pinned
c=p/'.lake/packages/Cli';s.run(['git','clone','--quiet','--no-hardlinks',up,c],check=True);assert s.check_output(['git','-C',c,'rev-parse','HEAD'],text=True).strip()==pinned
s.run(['git','-C',c,'remote','set-url','origin','https://github.com/leanprover/lean4-cli.git'],check=True)
source={'source':head,'base':base,'selectedTestSource':'7a53c74723f3b0125bf7fb044e95654a0b43e1d4','archiveSource':head,'archiveSHA':sha(data),'configHashesBeforeFirstBuild':conf,'sdk':old['sdk'],'Cli':pinned}
(d/'source.json').write_text(json.dumps(source,indent=1));(d/'rev').write_text(head);assert not (p/'.lake/build').exists()
env={k:v for k,v in os.environ.items() if k not in ('LEAN_PATH','LEAN_SRC_PATH')};env['PATH']=str(sdk)+os.pathsep+env['PATH'];start=time.monotonic()
with (d/'build.log').open('w') as log:s.run([sdk/'lake','build','patchelf'],cwd=p,env=env,check=True,stdout=log,stderr=s.STDOUT)
(d/'build.seconds').write_text(str(round(time.monotonic()-start,3)))
native=p/'.lake/build/bin/patchelf';os.link(native,d/'candidate')
f=next(r.glob('research/**/normal-native-7a42dc63f/bindings.py'));body=f.read_text().replace("assert head=='7a42dc63f01d38cd2071615a70e5900da80a5789'","assert head=="+repr(head));cut=body.index("parentLedger=authority/")
tail="""parent=json.loads(gzip.decompress((authority / PARENTFILE).read_bytes()))
assert parent['source']==identity['selectedTestSource']
result['candidateDiff']={'added':added,'deleted':deleted,'newModules':sorted(set(records)-set(parent['modules'])),'priorMainPhysical':parent['cost']['physical']}
with gzip.open(args.output or S/'main.json.gz','wt')as f:json.dump(result,f,sort_keys=True)
print(result['cost'])
"""
prior=oldpath.with_name('main.json.gz');assert sha(prior.read_bytes())=='7287c130ca8e8ab5e591395faa98242dffb566893d881432fec750123dfb0982'
(d/'bindings.py').write_text(body[:cut]+tail.replace('PARENTFILE',repr(str(prior.relative_to(r)))))
s.run([sys.executable,d/'bindings.py',d,'--repository',r],check=True)
