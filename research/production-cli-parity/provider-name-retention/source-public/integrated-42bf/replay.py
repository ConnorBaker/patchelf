"""python3 replay.py REPO SDK_BIN MATCHED_ECBF_224 [--output-dir NEW]"""
import argparse, gzip, json, os, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path
from hashlib import sha256
from graphlib import TopologicalSorter
from io import BytesIO

here=Path(__file__).resolve().parent
P='42bfde9a0ee214e415107ce7b4c00a8011b51130'
OLD='8c0010ed71615b02f4b1cc538a32185d9d9178b4'
PUBLIC='research/production-cli-parity/provider-name-retention/source-public/partial-joined'
TERMINAL='research/lean-api-audits/mixed-plan-feasibility/provider-commutation/terminal-cache'
START='research/production-cli-parity/provider-name-retention'
def run(*args,**kw):return subprocess.run(args,check=True,**kw)
def sha(path):return sha256(path.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser()
    for key in ['repo','sdk','parent']:ap.add_argument(key,type=lambda s:Path(s).resolve())
    ap.add_argument('--verified',action='store_true',help='third argument is the completed read-only selected prefix')
    ap.add_argument('--output-dir',type=lambda s:Path(s).resolve())
    args=ap.parse_args()
    def git(commit,name):return subprocess.check_output(['git','-C',args.repo,'show',commit+':'+name])
    old=json.loads(gzip.decompress(git(OLD,PUBLIC+'/bindings.json.gz')))
    table=json.load(gzip.open(here/'bindings.json.gz'))
    def execute(d):
        w=args.parent if args.verified else d/'work'
        if not args.verified:w.mkdir()
        env={**os.environ,'LEAN_PATH':str(w),'PATH':str(args.sdk)+':'+os.environ['PATH']}
        (d/'version').write_bytes(git(P,'version'))
        for m in TopologicalSorter({k:list(r['deps']) for k,r in table.items()}).static_order():
            b=m.replace('.','/');f=w/(b+'.lean')
            r=table[m];prior=old.get(m,{})
            if not args.verified:
                f.parent.mkdir(parents=True,exist_ok=True)
                for ext,digest in prior.get('facets',{}).items():assert sha(args.parent/(b+ext))==digest,(m,ext)
            if m in ['Guard','Closure']:source=git('2ccaab9d305533e26d12cb2ffde61ffe86c76937',TERMINAL+'/'+m+'.lean')
            elif m=='Shared':source=git('ad12c5fbc0888486e0b7e2ce8d33e232c251872d',TERMINAL+'/wp/Shared.lean')
            elif (here/'src'/f.name).is_file():source=(here/'src'/f.name).read_bytes()
            elif prior['source']!=r['source']:source=git(P,'lean/'+b+'.lean')
            else:source=(args.parent/(b+'.lean')).read_bytes();assert sha256(source).hexdigest()==prior['source']
            assert sha256(source).hexdigest()==r['source'],m
            if not args.verified:
                f.write_bytes(source)
                if prior.get('source')==r['source'] and prior.get('deps')==r['deps'] and prior.get('facets')==r['facets']:
                    for ext in r['facets']:
                        if ext!='.lean':shutil.copyfile(args.parent/(b+ext),w/(b+ext))
                else:run(args.sdk/'lean','-DwarningAsError=true','-o',b+'.olean',b+'.lean',cwd=w,env=env)
            for ext,digest in r['facets'].items():assert sha(w/(b+ext))==digest,(m,ext)
            raw=subprocess.check_output([args.sdk/'lean','--deps',b+'.lean'],env=env,cwd=w,text=True)
            actual={str(p.relative_to(w).with_suffix('')).replace('/','.') :sha(p) for p in map(Path,raw.splitlines()) if p.is_relative_to(w)}
            assert actual==r['deps'],m
        for m in ['Shared','Closure','ChangedProvider','StandaloneProvider']:run(args.sdk/'leanchecker',m,cwd=w,env=env)
        def extract(commit,path,out):
            with tarfile.open(fileobj=BytesIO(git(commit,path))) as z:z.extractall(out,filter='data')
        c=d/'terminal';c.mkdir()
        extract('2ccaab9d305533e26d12cb2ffde61ffe86c76937',TERMINAL+'/inputs.tar.gz',c)
        (c/'inject.py').write_bytes(git('2ccaab9d305533e26d12cb2ffde61ffe86c76937',TERMINAL+'/inject.py'));run(sys.executable,'inject.py',cwd=c)
        (c/'Calls.lean').write_bytes(git('2ccaab9d305533e26d12cb2ffde61ffe86c76937',TERMINAL+'/Calls.lean'))
        b=subprocess.check_output([args.sdk/'lean','--run',c/'Calls.lean','original','split','disjoint','coherent-29','partial-29'],env=env,cwd=c)
        assert b==git('2ccaab9d305533e26d12cb2ffde61ffe86c76937',TERMINAL+'/src.log')
        for f,h in json.loads(git('2ccaab9d305533e26d12cb2ffde61ffe86c76937',TERMINAL+'/normal-bytes.json')).items():assert sha(c/f)==h
        b=subprocess.check_output([args.sdk/'lean','--run',here/'PartialNames.lean','coherent-29','partial-29','partial-29-VER_2.normal','partial-29-other.so.normal'],env=env,cwd=c)
        assert b==(here/'partial.log').read_bytes()
        c=d/'grouped';c.mkdir();cases=c/'cases';out=c/'outputs';out.mkdir();cases.mkdir()
        extract('6b28846048289650190e9687cf5dd21d389a93d5',START+'/fixtures.tar.gz',cases)
        for f in ['grid.py','makecase.py']:(c/f).write_bytes(git('6b28846048289650190e9687cf5dd21d389a93d5',START+'/'+f))
        (c/'generate.py').write_bytes(git('cf02e9f07a9f352b00203a26baeb2dcd54a51428',START+'/original-group/generate.py'))
        run(sys.executable,'grid.py',cwd=c)
        run(sys.executable,'-c','from pathlib import Path; import makecase; makecase.extra(Path.cwd())',cwd=c)
        run(sys.executable,'-c','from pathlib import Path;import sys,generate;generate.generate(sys.argv[1],Path("cases"))',args.repo,cwd=c)
        (c/'CertCases.lean').write_bytes(git(OLD,PUBLIC+'/CertCases.lean'))
        log=subprocess.check_output([args.sdk/'lean',c/'CertCases.lean'],cwd=w,env={**env,'PROVIDER_CASES':str(cases),'PROVIDER_OUTPUTS':str(out)})
        assert log==git(OLD,PUBLIC+'/cases.log')
        assert {f.name:sha(f) for f in out.iterdir()}==json.loads(git(OLD,PUBLIC+'/outputs.json'))
        ordinary=c/'normal';ordinary.mkdir()
        run(args.sdk/'lean',here/'GroupCalls.lean',cwd=w,env={**env,'PROVIDER_CASES':str(cases),'PROVIDER_OUTPUTS':str(ordinary)})
        for f in out.iterdir():assert f.read_bytes()==(ordinary/f.name.rsplit('-',1)[0]).read_bytes()
        print(f'PASS {len(table)} modules, {sum(len(r["deps"]) for r in table.values())} project imports; four kernels and both command grids')
    if args.output_dir:
        args.output_dir.mkdir();execute(args.output_dir)
    else:
        with tempfile.TemporaryDirectory() as td:execute(Path(td))
if __name__=='__main__':main()
