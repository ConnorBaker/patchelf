"""Check every first-byte mask on the frozen last31 GNU package. Optionally register Nix outputs."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,runpy,shutil,subprocess,tempfile
from prepare import prepare

HERE=Path(__file__).resolve().parent
RESEARCH=next(p for p in HERE.parents if p.name=='research')
RUNTIME=RESEARCH/'production-cli-parity/runtime-path-stop'
def packed(f):return json.loads(gzip.decompress(f.read_bytes()))
def sha(b):return hashlib.sha256(b).hexdigest()

def registered(w,files,target):
    cfg=next(RESEARCH.rglob('typed-first-9459/final-file/scan.nix'))
    nix=Path('/nix/var/nix/profiles/default/bin')
    def call(name,*argv):return subprocess.check_output([nix/name,'--store','daemon',*argv],text=True,stderr=subprocess.DEVNULL).strip()
    results={}
    for label,file in files.items():
        args=['--eval-store','daemon','--option','sandbox','false','--option','substitute','false',cfg,'--argstr','elf',file]
        drv=call('nix-instantiate',*args)
        inputs=call('nix-store','-q','--references',drv).splitlines()
        assert str(target) in inputs
        out=Path(call('nix-build','--no-out-link',*args))
        refs=call('nix-store','-q','--references',out).splitlines()
        assert file.read_bytes()==out.read_bytes()
        assert (str(target) in refs)==(target.name[:32].encode() in out.read_bytes())
        results[label]=dict(drv=drv,output=str(out),references=refs)
    return results

def replay(w,lib,sdk,scan,register):
    repo=RESEARCH.parent
    pins=packed(HERE.parents[1]/'ordinary-source/parent-vm.json.gz')
    assert sha((sdk/'lean').read_bytes())==packed(HERE.parents[3]/'bindings.json.gz')['sdk']
    for n,fs in pins['facets'].items():
        for e,h in fs.items():assert sha((lib/(n.replace('.','/')+e)).read_bytes())==h
    assert sha(scan.read_bytes())=='059d1ed350b1cbd9ac494d9528ad6c9be05c223a1f1b1f73fdf6a3430f6a338e'
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(w)+':'+str(lib)}
    def invoke(*args,check=True):
        return subprocess.run(args,cwd=w,env=env,check=check,text=True,capture_output=True,timeout=300)
    subprocess.run(['python3',HERE.parent/'make.py',w],cwd=repo,check=True)
    prepare(HERE,repo,w)
    invoke('cc','-Wall','-Werror',HERE.parent/'client.c','-ldl','-o','client')
    invoke('cc',RUNTIME/'public-symbol-choice/mapped-paths/path.c','-ldl','-o','path-reader')
    strict=['-DmaxHeartbeats=200000','-DwarningAsError=true']
    axioms=''
    for n in ['Clean','Bits','ReadSlot','Edit']:
        r=invoke(sdk/'lean',*strict,'-o',n+'.olean',n+'.lean')
        if n=='Clean':axioms=r.stdout.strip()
    assert axioms=="'NixSlot.feasible' depends on axioms: [propext, Classical.choice, Quot.sound]"
    invoke(sdk/'leanchecker','Clean','Edit')
    g=json.loads((w/'geometry.json').read_text());fixture=g['last31']
    target=Path(fixture['old']).parent;key=target.name[:32]
    src=w/'last31.so';pos=fixture['file'];va=str(fixture['va']);assert src.read_bytes().count(key.encode())==1
    old=packed(HERE.parent/'verified.json.gz');assert old['out']['last31.so']['sha256']==sha(src.read_bytes())
    assert (target/'lib/libseccomp.so.2').is_file() and not (target/'path').exists()
    multi=w/'duplicate.so';multi.write_bytes(src.read_bytes()+b'\x00'+key.encode()+b'\x00')
    def edit(source,mode,m,label):
        out=w/label
        r=invoke(sdk/'lean',*strict,'--run','Edit.lean',source,va,mode,str(m),out,check=False)
        assert (r.returncode==0)==out.exists()
        return {'return':r.returncode,'out':r.stdout.strip(),'diagnostic':r.stderr.strip()}
    controls={'preferred':edit(src,'fixed',127,'preferred'),'allBits':edit(src,'fixedClean',255,'allBits'),
              'otherCopy':edit(multi,'fixedClean',127,'otherCopy'),'export':edit(w/'all32.so','fixedClean',127,'export')}
    assert 'whole registered byte' in controls['allBits']['diagnostic']
    assert 'conflicts with an elected source read' in controls['export']['diagnostic']
    assert not controls['preferred']['return'] and not controls['otherCopy']['return']
    allOut=w/'masks';allOut.mkdir()
    completed=invoke(sdk/'lean',*strict,'--run','Edit.lean','sweep',src,va,allOut)
    assert len(completed.stdout.splitlines())==255
    baseline=(w/'preferred').read_bytes()
    assert sha(baseline)==old['out']['last31-mask255']['sha256']
    def membership(path):
        result=invoke(scan,path,target.name).stdout.strip()
        assert result in ['',target.name]
        return bool(result)
    assert membership(w/'preferred') and membership(w/'otherCopy') and membership(w/'all32.so')
    assert invoke(w/'client',w/'otherCopy',fixture['export'],va,'127',key[1:]).stdout.strip()=='42 115 127'
    assert invoke(w/'path-reader',w/'otherCopy').stdout.strip()=='29 x'
    hashes={}
    for mask in range(255):
        out=allOut/str(mask);data=out.read_bytes();byte=115^(255^mask)
        expected=bytearray(baseline);expected[pos]=byte
        assert expected==data and not membership(out)
        assert invoke(w/'client',out,fixture['export'],va,str(mask),key[1:]).stdout.strip()==f'42 {115&mask} {mask}'
        assert invoke(w/'path-reader',out).stdout.strip()=='29 x'
        hashes[str(mask)]=sha(data)
    assert len(set(hashes.values()))==255
    result=dict(source=sha(src.read_bytes()),geometry=fixture,axioms=axioms,controls=controls,
                masks=hashes,otherCopy=sha((w/'otherCopy').read_bytes()),preferred=sha(baseline))
    if register:
        result['registered']=registered(w,dict(original=src,preferred=w/'preferred',mask127=allOut/'127',
                                         mask191=allOut/'191',otherCopy=w/'otherCopy',all32=w/'all32.so'),target)
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['lib','sdk','scanner']:p.add_argument(name,type=Path)
    p.add_argument('--register',action='store_true');p.add_argument('--record',action='store_true');a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-nix-mask-replay-') as w:
        result=replay(Path(w),a.lib.resolve(),a.sdk.resolve(),a.scanner.resolve(),a.register)
    receipt=HERE/'results.json.gz'
    if a.record:
        assert a.register
        receipt.write_bytes(gzip.compress(json.dumps(result,sort_keys=True,indent=2).encode(),mtime=0))
    else:
        expected=packed(receipt);assert all(expected[k]==v for k,v in result.items())
    print('Verified all',len(result['masks']),'feasible masks, controls and',len(result.get('registered',{})),'registrations')
