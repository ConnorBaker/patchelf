"""Replay existing source qualification and literal native/semantic comparators on bound products."""
import argparse,gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
parser=argparse.ArgumentParser()
for n in ('repo','product','source','permuted','cached','lean','note-probe','out'):
    parser.add_argument('--'+n,type=Path,required=True)
for n in ('old-imports','current-imports'): parser.add_argument('--'+n,required=True)
parser.add_argument('--expected-native-sha256',default='0249c776dbc07a971a5906edd7cb4abe7c9d7379e3e0ba70677f999b62332440')
a=parser.parse_args(); here=Path(__file__).resolve().parent
out=a.out.resolve();out.mkdir()
base=a.repo/'research/production-cli-parity'
old=base/'path-version-needs/fitting-source-choice/mode-source/checked/independent'
nix=base/'installed-nix-version-needs'
ns=nix/'new-spelling'
cache=ns/'cached-original'
sys.dont_write_bytecode=True;sys.path.insert(0,str(ns))
from client import native
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def call(*argv,imports=None):return subprocess.check_output(argv,env=dict(os.environ,**({'LEAN_PATH':imports} if imports else {})),text=True)
assert sha(a.product)==a.expected_native_sha256
assert sha(a.note_probe)=='1b933f9e918911849819edb7b9a643cf3c6fab7bab14c016ca894e863260e1a6'
before=json.loads((old/'receipt.json').read_text())['inputsAndRecordedNativeOutputs']
d08=json.loads(gzip.decompress((cache/'joint/native.json.gz').read_bytes()))
spec=json.loads(gzip.decompress((nix/'requests.json.gz').read_bytes()))['sources']
report={'native':sha(a.product),'modes':{},'cache':{}}
for source,stem,control in [(a.source,'source','canonical-source'),(a.permuted,'split-order-source','permuted-source')]:
    assert sha(source)==before[control]['sha256']
    outs=[]
    for mode in ('run','force'):
        key=stem+'-'+mode; target=out/(key+'.so'); opts=['--force-rpath'] if mode=='force' else []
        call(a.product,*opts,'--set-rpath','$ORIGIN/providers','--output',target,source)
        assert sha(target)==before[key]['sha256']
        outs.append(target);report['modes'][key]=sha(target)
    r=call(a.lean,'--run',old/'CheckOutput.lean',source,*outs,imports=a.old_imports)
    assert r.splitlines()==['force=false exact=196977','force=true exact=196977']
    report['modes'][control]=dict(original=sha(source),originalQualification=r.splitlines())
for role in ('cli','lib'):
    item=d08['cached'][role]; src=a.cached/(role+'-cached'); directory=out/role;directory.mkdir()
    target=directory/Path(spec[role]['path']).name;provider=Path(spec[role]['provider']); pd=directory/'providers';pd.mkdir();(pd/provider.name).symlink_to(provider)
    request=directory/'request';request.write_bytes(item['request'].encode())
    assert sha(src)==item['cached']
    call(a.product,'--set-rpath',item['request'],'--output',target,src)
    assert sha(target)==item['edits']['lean']['sha256']
    rows=json.loads(call(sys.executable,cache/'joint/symbol-rows.py',src,target))
    assert rows==json.loads((cache/'joint'/(role+'-rows.json')).read_text())
    offsets=['820','8391468'] if role=='cli' else ['1806964']
    tests=call(a.lean,'--run',here/'Compare.lean',src,target,request,*offsets,imports=a.current_imports).splitlines()
    assert tests==['none ok',*['(some '+i+') initial object data changed' for i in offsets]]
    status,stdout,private=native(target,role,provider,Path(spec['cli']['path']))
    assert status==0 and json.loads(stdout)['url']=='dummy://' and private
    report['cache'][role]=dict(original=sha(src),published=sha(target),rows=rows,tests=tests,privateProvider=private,guest=json.loads(stdout))
    if role=='cli':
        notes=json.loads(call(sys.executable,cache/'note-reads.py',a.note_probe,src,target))
        assert notes==d08['noteReads'][:2]
        report['cache'][role]['nativeNoteReads']=notes
print(json.dumps(report,indent=2))
