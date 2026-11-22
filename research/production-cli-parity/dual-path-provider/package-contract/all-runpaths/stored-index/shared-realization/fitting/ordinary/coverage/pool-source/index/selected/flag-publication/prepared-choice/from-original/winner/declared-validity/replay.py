"""Rebuild the stronger 599 chooser on the authenticated parent and replay its actual outcomes."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent / 'replay.py'))
BASE = json.loads(gzip.decompress((HERE.parent/'599-bindings.json.gz').read_bytes()))
ACTUAL = json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
RESULTS = json.loads((HERE/'results.json').read_text())
sha = PARENT['digest']

def authenticate():
    assert sha(HERE.parent/'599-bindings.json.gz')==RESULTS['parentBindings']
    assert sha(HERE/'bindings.json.gz')==RESULTS['candidateBindings']
    native=json.loads((HERE.parent/'results.json').read_text())['599']['nativeLedger']
    ledger=PARENT['repo']/native
    assert sha(ledger)==RESULTS['nativeLedger']
    bound=json.loads(gzip.decompress(ledger.read_bytes()))
    assert bound['source']==RESULTS['baseline']==PARENT['revisions']['599']
    for n in ACTUAL:
        if n in bound['modules']:
            rec=bound['modules'][n]
            assert (BASE[n]['sourceSHA'],BASE[n]['facets'])==(rec['sourceSHA'],rec['facets']),n

def rel(name):
    return Path(*name.split('.')).with_suffix('.lean')

def replay(args, sdk, upper, lower, tmp):
    proof, library = tmp/'proof',tmp/'lib'
    proof.mkdir(); library.mkdir()
    (tmp/'version').write_bytes(PARENT['parent']['base']['old']['git'](PARENT['repo'],PARENT['revisions']['599'],'version'))
    env = os.environ | dict(LEAN_PATH=f'{proof}:{library}',PATH=f"{sdk}:{os.environ['PATH']}")
    def run(*cmd,cwd=proof):
        return subprocess.check_output(cmd,cwd=cwd,env=env,text=True)
    assert 'version 4.29.1' in run(sdk/'lean','--version')
    def edges(folder, r, roots):
        ds = []
        for line in run(sdk/'lean','--deps',r,cwd=folder).splitlines():
            file = Path(line)
            if file.is_relative_to(sdk.parent): continue
            origin = next(rr for rr in roots if file.is_relative_to(rr))
            assert file.is_file(),file
            ds.append('.'.join(file.relative_to(origin).with_suffix('').parts))
        return ds
    # The baseline donor may have unrelated modules. Authenticate just the
    # parent closure used by this candidate, including the exact nonpublic facets.
    for name, row in ACTUAL.items():
        r = rel(name); to = library if PARENT['product'](name) else proof
        out = to/r; out.parent.mkdir(parents=True,exist_ok=True)
        if name not in BASE:
            shutil.copyfile(HERE/r,out)
            continue
        original = BASE[name]
        old = (lower if to==library else upper)/r
        assert sha(old)==original['sourceSHA'],name
        shutil.copyfile(old,out)
        for ext,h in original['facets'].items():
            assert sha(old.with_suffix(ext))==h,(name,ext)
        if name not in RESULTS['rebuilt']:
            assert row['facets']==original['facets']
            for ext in row['facets']:
                os.link(old.with_suffix(ext),out.with_suffix(ext)) if (
                    old.stat().st_dev==out.stat().st_dev) else shutil.copyfile(old.with_suffix(ext),out.with_suffix(ext))
    subprocess.run(['patch','-p1','--quiet','-i',HERE/'trial.patch'],cwd=tmp,check=True)
    done=set()
    def compile_one(n):
        if n in done: return
        row=ACTUAL[n]
        for dep in row['direct']: compile_one(dep)
        folder = library if PARENT['product'](n) else proof
        r=rel(n); source=folder/r
        assert sha(source)==row['sourceSHA'] and len(source.read_text().splitlines())==row['physical'],n
        assert edges(folder,r,[proof,library])==row['direct'],n
        if n in RESULTS['rebuilt']:
            run(sdk/'lean','-DwarningAsError=true','-o',r.with_suffix('.olean'),r,cwd=folder)
        for ext,h in row['facets'].items(): assert sha(source.with_suffix(ext))==h,(n,ext)
        done.add(n)
    for n in ACTUAL: compile_one(n)
    for n in ['PublicWinner','Implication','ValidPairLaw']: run(sdk/'leanchecker',n)
    shutil.copyfile(HERE/'AuditValid.lean',proof/'AuditValid.lean')
    assert run(sdk/'lean','-DwarningAsError=true','AuditValid.lean').strip().splitlines()==RESULTS['audit']
    print(len(done),'authenticated modules and complete strict chooser kernel',flush=True)
    controls(args,sdk,proof,env,tmp,run)

def check_single_write(sdk,proof,env,tmp,src):
    target=tmp/'missing'/'leaf';trace=tmp/'write.trace'
    proc=subprocess.run(['strace','-f','-qq','-e','trace=openat,chmod','-o',trace,
        sdk/'lean','--run','BaseOutput.lean',src,target],cwd=proof,env=env,text=True,capture_output=True)
    attempts=[line for line in trace.read_text().splitlines() if str(target) in line and 'O_WRONLY' in line]
    assert proc.returncode!=0 and len(attempts)==1 and 'ENOENT' in attempts[0] and not target.exists()

def controls(args,sdk,proof,env,tmp,run):
    for label in args.cases:
        src,out = tmp/('in-'+label),tmp/('out-'+label)
        if label in ['40','43']:
            geom=runpy.run_path(str(PARENT['parent']['publication']/'replay.py'))
            src.write_bytes(geom['with_os'](geom['zero_comment'](args.original.read_bytes()),int(label),1))
            row=RESULTS['issued'][label]
            assert sha(src)==row['source']
            assert run(sdk/'lean','--run','ValidCase.lean',src,out).strip()==row['message']
            assert sha(out)==row['output']
            assert run(sdk/'lean','--run','Restored.lean',src).strip().splitlines()==RESULTS['restorations'][label]
            changed,chosen=tmp/('hole-'+label),tmp/('chosen-'+label)
            obs=run(sdk/'lean','--run','RestoredCommand.lean',src,'983144',changed,chosen).strip()
            spec=RESULTS['populated'][label]
            assert obs==spec['observation'] and sha(changed)==spec['source']
            assert (sha(chosen) if chosen.is_file() else None)==spec['output']
            if label=='43' and args.single_write:
                check_single_write(sdk,proof,env,tmp,src)
        elif label=='96':
            geom=runpy.run_path(str(PARENT['parent']['publication']/'replay.py'))
            src.write_bytes(geom['with_os'](geom['zero_comment'](args.original.read_bytes()),96,1))
            row=RESULTS['source96'];assert sha(src)==row['source']
            proc=subprocess.run([sdk/'lean','--run','ValidCase.lean',src,out],cwd=proof,env=env,text=True,capture_output=True)
            assert proc.returncode!=0 and (proc.stdout+proc.stderr).strip()==row['declined'] and not out.exists()
        elif label=='foreign':
            for name,spec in RESULTS['foreign'].items():
                source=tmp/name;dest=tmp/(name+'.edited')
                source.write_bytes(PARENT['parent']['base']['old']['git'](
                    PARENT['repo'],PARENT['revisions']['599'],spec['path']))
                assert sha(source)==spec['source']
                assert run(sdk/'lean','--run','OptionCase.lean',source,dest,'force').strip()==''
                assert sha(dest)==spec['output']
        elif label=='alternate':
            # Recreate the independent wire family used in the native 599 replay.
            stored=next(x for x in HERE.parents if x.name=='stored-index')
            boundary=runpy.run_path(str(stored/'wire-validity/ordinary-599/replay.py'))
            fixture=runpy.run_path(str(boundary['FIX']/'fixture.py'))
            pool=tmp/'alternate';pool.mkdir()
            fixture['generate'](pool)
            subprocess.run([sys.executable,'-B',boundary['HERE'].parent/'fixtures.py',boundary['FIX'],pool],check=True)
            data=(pool/'control').read_bytes()
            sections=fixture['sections'](data)
            _,dh,dyn=sections['.dynamic']; _,_,sym=sections['.dynsym']
            start,end=dyn[4],dyn[4]+dyn[5]
            k=next(i for i in range(start,end,16) if struct.unpack_from('<Q',data,i)[0]==29)
            for n in ['29','30']:
                buf=bytearray((pool/n).read_bytes());struct.pack_into('<I',buf,dh+40,sym[6])
                (pool/('same'+n)).write_bytes(buf)
                buf[k:end]=buf[k+16:end]+bytes(16)
                (pool/('new'+n)).write_bytes(buf)
            for expected in RESULTS['alternate']:
                initial=pool/expected['case'];dest=pool/'issued';dest.write_bytes(b'destination sentinel\n')
                assert sha(initial)==expected['source']
                proc=subprocess.run([sdk/'lean','--run','OptionCase.lean',initial,dest,expected['mode']],
                    cwd=proof,env=env,capture_output=True,text=True)
                assert (proc.returncode,proc.stdout,proc.stderr.strip(),sha(dest))==(
                    expected['status'],'',expected['message'],expected['output'])
        elif label=='init':
            src.write_bytes(gzip.decompress(PARENT['parent']['base']['old']['git'](
                PARENT['repo'],'411ec78a6','lean/tests/fixtures/init-source.so.gz')))
            row=RESULTS['issued'][label]
            assert sha(src)==row['source']
            run(sdk/'lean','--run','BaseOutput.lean',src,out)
            assert sha(out)==row['output']
            data=bytearray(out.read_bytes())
            table,=struct.unpack_from('<Q',data,40)
            width,count,names=struct.unpack_from('<HHH',data,58)
            strings,=struct.unpack_from('<Q',data,table+names*width+24)
            fields={}
            for i in range(count):
                base=table+i*width
                ix,=struct.unpack_from('<I',data,base)
                fields[data[strings+ix:data.index(0,strings+ix)].decode()]=base+24
            assert struct.unpack_from('<QQ',data,fields['.comment'])==(65536,45)
            struct.pack_into('<Q',data,fields['.comment'],struct.unpack_from('<Q',data,fields['.text'])[0])
            bad=tmp/'supplied-overlap';bad.write_bytes(data)
            assert sha(bad)==RESULTS['overlap']
            assert run(sdk/'lean','--run','Decision.lean',src,out,bad).strip().splitlines()==RESULTS['controls']
            assert run(sdk/'lean','--run','FirstError.lean',src,bad).strip()==RESULTS['earlierError']
            assert run(sdk/'lean','--run','Restored.lean',src).strip().splitlines()==RESULTS['restorations'][label]
        print(label,'passed',flush=True)

def main():
    authenticate()
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sdk',type=Path)
    cli.add_argument('--product',required=True,type=Path,help='original flattened source and normal 599 facets')
    cli.add_argument('--bound-upper',type=Path,help='previously bound parent research sources and facets')
    cli.add_argument('--original',type=Path,default=Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7')
    cli.add_argument('--cases',nargs='*',choices=['40','43','96','init','alternate','foreign'],default=['40','43','init','alternate','foreign'])
    cli.add_argument('--single-write',action='store_true',help='use strace on the missing destination for 43')
    args=cli.parse_args()
    def run(sdk,upper,lower):
        with tempfile.TemporaryDirectory(prefix='patchelf-valid-pair-') as d:
            replay(args,sdk,upper.resolve(),lower.resolve(),Path(d))
    if args.bound_upper:
        run(args.sdk.resolve(),args.bound_upper,args.product)
    else:
        args.revision='599'
        PARENT['verify'](args,controls=lambda a,r,u,s,_:run(s,u,r/'lib'))
if __name__=='__main__':
    main()
