"""Rebuild the two affected modules over the verified 2038804be VM and exercise the real commands."""
from pathlib import Path
import argparse, concurrent.futures, gzip, hashlib, json, os, shutil, subprocess, sys, tempfile
HERE=Path(__file__).resolve().parent
REPO=next(p for p in HERE.parents if (p/'.git').exists())
REF=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(m):return Path(*m.split('.')).with_suffix('.lean')
def main():
    parse=argparse.ArgumentParser(description=__doc__);parse.add_argument('sdk',type=Path);parse.add_argument('parent',type=Path)
    parse.add_argument('--upstream',type=Path,default=REF);args=parse.parse_args()
    sdk=args.sdk.resolve();base=args.parent.resolve();ref=args.upstream.resolve()
    assert h(ref)=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    z=json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()));old=z['base'];new=old|z['changes']
    expected=json.loads(gzip.decompress((HERE/'matrix.json.gz').read_bytes()))
    with tempfile.TemporaryDirectory(prefix='replay-trace-add-') as temp:
        d=Path(temp);work=d/'lean';work.mkdir()
        env=os.environ|{'LEAN_PATH':str(work),'PATH':str(sdk)+':'+os.environ['PATH']}
        def run(args,cwd=work,env=env):return subprocess.run(args,cwd=cwd,env=env,check=True,capture_output=True,text=True).stdout
        def verify(root,g,m):
            r=g[m];f=root/rel(m);assert h(f)==r['source'],m
            for ext,digest in r['facets'].items():assert h(f.with_suffix(ext))==digest,(m,ext)
        for m in old:
            verify(base,old,m);f=work/rel(m);f.parent.mkdir(parents=True,exist_ok=True)
            for ext in ['.lean',*old[m]['facets']]:
                dst=f.with_suffix(ext)
                if m in ['Patchelf.CLI.Flags','Patchelf.Main']:
                    if ext=='.lean':shutil.copyfile((base/rel(m)).with_suffix(ext),dst)
                else:shutil.copyfile((base/rel(m)).with_suffix(ext),dst)
        (d/'version').write_bytes(subprocess.check_output(['git','show',z['parent']+':version'],cwd=REPO))
        subprocess.run(['patch','-s','-p1','-i',HERE/'add-debug.patch'],cwd=d,check=True)
        for name in ['TraceAction','Entry']:shutil.copyfile(HERE/rel(name),work/rel(name))
        for name in ['Patchelf.CLI.Flags','Patchelf.Main','TraceAction','Entry']:
            f=rel(name);out=run([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f])
            verify(work,new,name)
            if name=='Entry':assert out==(HERE/'axioms.txt').read_text()
        def edges(m):
            requested=run([sdk/'lean','--deps',rel(m)]).splitlines()
            found={'.'.join(Path(x).relative_to(work).with_suffix('').parts) for x in requested if Path(x).is_relative_to(work)}
            assert sorted(found)==new[m]['direct'],m
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(edges,new))
        run([sdk/'leanchecker','--fresh','Entry'])
        runner=d/'MainOnly.lean';runner.write_text('import Patchelf.Main\n')
        for key,cmd,root in [('upstream',[ref],base),('source',[sdk/'lean','--run',runner],base),('final',[sdk/'lean','--run',runner],work)]:
            receipt=d/(key+'.json')
            run([sys.executable,'-B',HERE/'matrix.py',key,receipt,'--',*cmd],env=env|{'LEAN_PATH':str(root)})
            assert json.loads(receipt.read_text())['results']==expected[key],key
        print(json.loads((HERE/'cost.json').read_text()))
if __name__=='__main__':main()
