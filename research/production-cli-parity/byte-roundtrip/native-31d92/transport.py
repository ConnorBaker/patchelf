"""Compare complete process image, actual link inputs and compiler products on the two source revisions."""
import gzip,hashlib,json,subprocess,sys
from pathlib import Path
stage,researched,previous = map(lambda p:Path(p).resolve(),sys.argv[1:])
def load(p):return json.loads(gzip.decompress(p.read_bytes()))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def changes(a,b):return sorted(k for k in set(a)|set(b) if a.get(k)!=b.get(k))
b=load(stage/'bindings.json.gz');a=load(previous/'bindings.json.gz')
lib=stage/'product/lean'
exe=lib/'.lake/build/bin/patchelf'
subprocess.run(['cmp',stage/'previous',exe],check=True)
gitDiff=subprocess.check_output(['git','-C',researched,'diff','--name-only',a['revision'],b['revision']]).decode().splitlines()
assert gitDiff == ['lean/Patchelf/Elf/ByteRoundtrip.lean']
assert a['native']==b['native']==sha(exe)==sha(stage/'previous')
assert a['size']==b['size'] and a['objects']==b['objects']
assert b['sources'].keys()==a['sources'].keys()
assert changes(a['sources'],b['sources'])==['lean/Patchelf/Elf/ByteRoundtrip.lean']
assert a['setups'].keys()==b['setups'].keys()
for n,row in b['setups'].items():
    assert row['imports']==a['setups'][n]['imports'] and row['isModule']==a['setups'][n]['isModule'],n
main=set(b['setups']['Patchelf.Main']['imports'])|{'Patchelf.Main'}
assert 'Patchelf.Elf.ByteRoundtrip' not in main
assert all(a['roots'][n]==b['roots'][n] for n in main)
caps={}
for n in sorted(k for k in b['setups'] if k.startswith('Cli.')):
    rel=n.replace('.','/')+'.lean';path=lib/'.lake/packages/Cli'/rel
    git=subprocess.check_output(['git','-C',path.parent,'show',b['cli']+':'+rel])
    assert path.read_bytes()==git;caps[n]=sha(path)
suite=load(previous/'suite.json.gz')
assert suite['product']==a['revision'] and suite['native']==b['native'] and all(suite['same'].values())
r=dict(candidate=b['revision'],prior=a['revision'],native=b['native'],size=b['size'],objects=len(b['objects']),
       inputChanges=changes(a['sources'],b['sources']),artifactChanges=changes(a['artifacts'],b['artifacts']),
       publicModuleChanges=changes(a['roots'],b['roots']),setupCount=len(b['setups']),mainPublicMatching=len(main),cliSources=caps,
       priorSuiteSHA=sha(previous/'suite.json.gz'),priorSuitePin='3c143aead5e273d2d483dc1ad1133149ee77de3e',
       unchangedEnvironmentRequired=True,priorNativeProcessReceipts={n:sha(previous/(n+'.json.gz')) for n in ('rows','cache','edges','transitive','redundant')})
(stage/'transport.json').write_text(json.dumps(r,indent=2,sort_keys=True)+'\n')
