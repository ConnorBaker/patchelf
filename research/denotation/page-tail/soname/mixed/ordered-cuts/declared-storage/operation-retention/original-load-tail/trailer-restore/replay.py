"""Use the normal CLI's original readers and publication on one verified compiler prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
FRAME=runpy.run_path(str(HERE.parent/'native-frame.py'))
CANDIDATE='ef2009e6fe72b9e9afbdb12f1dce6ce04683e70b'
STORAGE=HERE.parents[2]
BIND=runpy.run_path(str(STORAGE.parent/'from-original/prepared/bind.py'))
REVERSE=['Patchelf.Elf.SymbolStarts','Patchelf.CLI.Maps','Patchelf.CLI.RenameNames',
         'Patchelf.Elf.InitialLoadTail','Patchelf.CLI.Flags','Patchelf.Main']
NEW={'Patchelf.Elf.InitialLoadTail','Patchelf.Elf.SymbolStarts'}

def command(args, **kw):
    return subprocess.run(args,check=True,text=True,capture_output=True,**kw).stdout.strip()

def stage(sdk,donor,work,kind):
    ledger=STORAGE/'normal-native-d11194a45/main.json.gz'
    assert BIND['sha'](ledger)=='0307a3266ef9e94ac516ce69ab67bb6525721728634605e07ed44b860d3078e8'
    lower=json.loads(gzip.decompress(ledger.read_bytes()))
    assert BIND['sha'](sdk/'lean')==lower['sdk']['lean']
    graph=lower['modules']
    target=work/kind;target.mkdir()
    leaf=lambda n:Path(*n.split('.')).with_suffix('.lean')
    for n,m in graph.items():
        if n in REVERSE:continue
        p=leaf(n);(target/p).parent.mkdir(exist_ok=True,parents=True)
        for ext,h in {'.lean':m['sourceSHA'],**m['facets']}.items():
            f=p.with_suffix(ext);src=(donor/f).resolve()
            assert BIND['sha'](src)==h
            if target.stat().st_dev==src.stat().st_dev:os.link(src,target/f)
            else:shutil.copyfile(src,target/f)
        assert not set(m['direct']).intersection(REVERSE)
    for n in REVERSE:
        p=leaf(n)
        (target/p).write_bytes(subprocess.check_output(['git','-C',HERE,'show',CANDIDATE+':lean/'+p.as_posix()]))
    (work/'version').write_bytes(subprocess.check_output(['git','-C',HERE,'show',CANDIDATE+':version']))
    f=target/leaf('Patchelf.Elf.InitialLoadTail')
    if kind!='direct':
        body=(HERE/'place.lean.txt').read_text()
        if kind=='runs':
            body=body[:body.index('def changes')]+(HERE/'runs.lean.txt').read_text()+body[body.index('def place'):]
            body=body.replace('← changes old src raw','changes old src raw')
        f.write_text(f.read_text().split('def place')[0]+body+'end Patchelf.Elf.ClassView.InitialLoadTail\n')
    f=target/leaf('Patchelf.CLI.Flags');s=f.read_text()
    marker='  let out ← cacheRemovalPublication input out alternative invalidateCache\n'
    assert s.count(marker)==1 and s.count('InitialLoadTail.place tails raw')==1
    args='input old.elf out' if kind!='direct' else 'out'
    if kind!='direct':s=s.replace('InitialLoadTail.place tails raw','InitialLoadTail.place tails src e raw')
    parse='      let old ← (parse input).mapError parseErrorMessage\n' if kind!='direct' else ''
    s=s.replace(marker,'  let out ← if (a.bytesValue "--set-rpath").isSome && input != out then do\n'+parse+
                '      let v ← ClassView.view input\n      ClassView.InitialLoadTail.place (← ClassView.InitialLoadTail.acquire v input) '+
                args+'\n    else pure out\n'+marker)
    f.write_text(s)
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(target)}
    flags=['-DwarningAsError=true']
    for n in REVERSE:
        f=leaf(n)
        command([sdk/'lean',*flags,'-o',f.with_suffix('.olean'),f],cwd=target,env=env)
    command([sdk/'leanchecker','Patchelf.Main'],cwd=target,env=env)
    partial=work/'inherited.json.gz'
    partial.write_bytes(gzip.compress(json.dumps({'modules':{k:v for k,v in graph.items() if k not in REVERSE}},sort_keys=True).encode(),mtime=0))
    records=BIND['collect'](['Patchelf.Main'],[target],sdk,partial)
    assert len(records['modules'])==len(graph)+len(NEW)
    (target/'MainOnly.lean').write_text('import Patchelf.Main\n')
    return target,env,records

def run(sdk,donor,native,work):
    sha=FRAME['public']['sha']
    assert sha(native.read_bytes())==FRAME['public']['NATIVE']
    inputs=work/'input';inputs.mkdir()
    runpy.run_path(str(STORAGE/'cases.py'))['make'](inputs)
    dest=work/'bin';dest.mkdir()
    libs=work/'lib';libs.mkdir()
    req=FRAME['public']['REQ']
    command(['cc','-shared','-fPIC','-nostdlib','-x','c','-','-o',libs/'long-directory-name'],
            input='int package_observation=917;')
    b=bytearray((inputs/'width96').read_bytes());assert b[304]==1;b[304]=0
    src=dest/'original';src.write_bytes(b);src.chmod(0o755)
    old160=dest/'orig160';old160.write_bytes(gzip.decompress((HERE.parents[1]/'contexts-c623/orig160.gz').read_bytes()));old160.chmod(0o755)
    source=src.read_bytes();raw={}
    for op in ('set-rpath','add-needed'):
        f=dest/op
        command([native,'--'+op,req,'--output',f,src]);raw[op]=f.read_bytes()
    image=raw['set-rpath']
    add=FRAME['abi']['add_layout'](source,raw['add-needed'],image,req)
    old=struct.unpack_from('<Q',source,40)[0];new=struct.unpack_from('<Q',image,40)[0]
    size=struct.unpack_from('<H',image,58)[0]*struct.unpack_from('<H',image,60)[0]
    live=bytearray(image);live[old:old+size]=live[new:new+size];struct.pack_into('<Q',live,40,old)
    flip=bytearray(image);off=next(i for i in range(old,old+size) if source[i]==image[i]==0);flip[off]=77
    fixed={'separated-rpath':image,'separated-add':add,'live-section-table':live,
           'agreeing-section-table':source.replace(b'libsample.so',b'libsimple.so'),'nonzero-in-old-zero':flip}
    report={};bindings={}
    for policy in ['direct','runs','gaps']:
        tier,env,records=stage(sdk,donor,work,policy)
        bindings[policy]=records
        if policy=='direct':
            # Extract the successful ADD160 route's real placement before retention.
            f=dest/'raw160';command([sdk/'lean','--run',HERE/'Probe.lean',old160,f],cwd=tier,env=env)
            fixed['placed160']=f.read_bytes()
        def observe(p,out):
            va,o,n=FRAME['interval'](p.read_bytes());out.chmod(0o755)
            o1=FRAME['linux'](p,va,n);o2=FRAME['glibc'](p,va,n)
            return {'originalTail':[sha(o1),sha(o2)],'length':n,'linuxTail':sha(FRAME['linux'](out,va,n)),
                    'glibcTail':sha(FRAME['glibc'](out,va,n)),'linuxExit':subprocess.run([out]).returncode,
                    'roles':FRAME['public']['roles'](out),
                    'provider':json.loads(command([sys.executable,'-IS',HERE.parent.parent/'reached-byte/guest.py',out]))['provider']}
        for label,orig,op in [('rpath96',src,'set-rpath'),('add96',src,'add-needed'),('add160',old160,'add-needed')]:
            out=dest/(policy+label);out.write_bytes(b'sentinel')
            p=subprocess.run([sdk/'lean','--run','MainOnly.lean','--'+op,req,'--output',out,orig],env=env,cwd=tier,capture_output=True,text=True)
            rec={'status':p.returncode,'stderr':p.stderr.strip(),'sha':sha(out.read_bytes()),'bytes':out.stat().st_size}
            if p.returncode:
                assert out.read_bytes()==b'sentinel'
            else:
                command([native,'validate',out])
                rec.update(observe(orig,out))
                assert [rec['linuxTail'],rec['glibcTail']]==rec['originalTail']
            report[policy+'/'+label]=rec
        body=(HERE/'Trace.lean.in').read_text()
        if policy=='direct':
            body=body.replace('let [mode,','let [_,')
            body='\n'.join(line for line in body.split('\n') if not line.startswith('  let old :='))
            body=body.split('  let spans')[0]+'''  let answer ← IO.ofExcept (place demand raw)
  IO.FS.writeBinFile dest answer
'''
        else:
            c='changes old src raw' if policy=='runs' else '← IO.ofExcept (changes old src raw)'
            body=body.replace('NEW_CHANGES',c)
        driver=tier/'TraceCase.lean';driver.write_text(body)
        for label,data in fixed.items():
            orig=old160 if label=='placed160' else src
            place=dest/'placement';place.write_bytes(data)
            for mode in (['point'] if policy=='direct' else ['broad','selected']):
                out=dest/'diagnostic';out.unlink(missing_ok=True)
                p=subprocess.run([sdk/'lean','-DwarningAsError=true','--run',driver,mode,orig,place,out],cwd=tier,env=env,text=True,capture_output=True)
                report[policy+'/'+label+'/'+mode]={'status':p.returncode,'message':(p.stdout or p.stderr).strip(),
                    'sha':sha(out.read_bytes()) if out.exists() else None,'size':out.stat().st_size if out.exists() else None}
    return report,bindings

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for n in ['sdk','donor','native']:p.add_argument(n,type=Path)
    p.add_argument('--record',action='store_true')
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-restore-study-') as temp:
        r,g=run(a.sdk.resolve(),a.donor.resolve(),a.native.resolve(),Path(temp))
    if a.record:
        (HERE/'results.json').write_text(json.dumps(r,indent=2)+'\n')
        (HERE/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(g,sort_keys=True).encode(),mtime=0))
    else:
        assert r==json.loads((HERE/'results.json').read_bytes())
        assert g==json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
    print({k:v['roots'] for k,v in g.items()})
