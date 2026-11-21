"""Recompile the certified package operation and check the recorded package runs."""
import argparse, json, os, shutil, subprocess as sp, sys, tempfile
from pathlib import Path
sys.dont_write_bytecode = True
from graph import graph
from product import digest, product, require

args = argparse.ArgumentParser()
this = Path(__file__).resolve().parent
args.add_argument('--repo',type=Path,help='Git checkout (default: checkout containing this script)')
args.add_argument('--sdk',type=Path,required=True,help='Lean SDK bin directory')
args.add_argument('--lower',type=Path,help='reuse this verified 17-module product tier')
mode = args.add_mutually_exclusive_group(required=True)
mode.add_argument('--editor',type=Path,help='replay package tests using the recorded editor or its .zst archive')
mode.add_argument('--apply',nargs=3,metavar=('SOURCE','RPATH','DESTINATION'),help='apply the certified operation')
a = args.parse_args()
repo = a.repo.resolve() if a.repo else Path(sp.check_output(
    ['git','-C',this,'rev-parse','--show-toplevel'],text=True).strip())
sdk = a.sdk.resolve()
common = 'research/production-cli-parity/dual-path-provider'
pin = '2be342edbe823b40a4f82661d99a322d0b20e437'
expected = json.loads((this/'bindings.json').read_text())
with tempfile.TemporaryDirectory(prefix='package-rpath-') as tmp:
    work = Path(tmp)/'upper'
    work.mkdir()
    lower = a.lower.resolve() if a.lower else Path(tmp)/'product'
    env = os.environ | {'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(work)+':'+str(lower)}
    def run(cmd,**kw):return sp.run(cmd,cwd=work,env=env,check=True,**kw)
    product(repo,sdk,lower,expected,a.lower is None,env|{'LEAN_PATH':str(lower)})
    for name in ['Selected','Runtime','Qualify','Election','Decode','SourceAction','Package','Count','Apply']:
        src = work/(name+'.lean')
        if name in ('Selected','Runtime','Qualify'):
            path = 'normalize/selector' if name=='Selected' else 'package-contract/retag'
            src.write_bytes(sp.check_output(['git','-C',repo,'show',f'{pin}:{common}/{path}/{src.name}']))
        else:shutil.copyfile(this/src.name,src)
        run([sdk/'lean','-DwarningAsError=true','-o',src.with_suffix('.olean'),src])
    for name in ('Election','Package','Count'):
        run([sdk/'leanchecker',name])
    require(graph(['Package','Count'],sdk,work,lower),expected,'source/interface/dependency graph')
    if a.apply:
        src,spell,dst = a.apply
        run([sdk/'lean','--run',work/'Apply.lean',Path(src).resolve(),spell,Path(dst).absolute()])
    else:
        editor = a.editor.resolve()
        if editor.suffix == '.zst':
            unpacked = Path(tmp)/'editor'
            with unpacked.open('wb') as out:
                run(['zstd','-dc',editor],stdout=out)
            unpacked.chmod(0o700)
            editor = unpacked
        require(digest(editor),'24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768','editor')
        output = run([sys.executable,this/'guest.py','--editor',editor,'--helpers',repo/common,
                      '--lean',sdk/'lean','--runner',work/'Apply.lean'],capture_output=True).stdout
        require(json.loads(output),json.loads((this/'guest.json').read_text()),'package replay')
        print('Source bindings, three kernels, independently reopened bytes and Bash provider controls passed.')
