"""Run the tracked 42bf command controls at an independently bound successor. Append a native path to compare actual files."""
import gzip, hashlib, io, json, os, shutil, subprocess, sys, tarfile, textwrap
from pathlib import Path
from types import SimpleNamespace
repo,sdk,d=map(lambda s:Path(s).resolve(),sys.argv[1:4])
here=repo/'research/production-cli-parity/provider-name-retention/source-public/integrated-42bf'
w=d/'work'
env={**os.environ,'LEAN_PATH':str(w),'PATH':str(sdk)+':'+os.environ['PATH']}
def run(*args,**kw):return subprocess.run(args,check=True,**kw)
def git(commit,name):return subprocess.check_output(['git','-C',repo,'show',commit+':'+name])
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
P='research/production-cli-parity/provider-name-retention'
args=SimpleNamespace(sdk=sdk,repo=repo)
if len(sys.argv)==4:
    # These frozen blocks contain just fixture generation, actual file commands, and result comparisons.
    old=git('ad16a8530ac99abcb1904ddde496ad2719ddf1be',P+'/source-public/integrated-42bf/replay.py').decode()
    context={'OLD':'8c0010ed71615b02f4b1cc538a32185d9d9178b4','PUBLIC':P+'/source-public/partial-joined','START':P,
             'TERMINAL':'research/lean-api-audits/mixed-plan-feasibility/provider-commutation/terminal-cache','BytesIO':io.BytesIO}
    exec(textwrap.dedent(old[old.index("        def extract("):old.index("        print(f'PASS")]), globals()|context)
    k=here.parent.parent/'provider-only'
    c=d/'pathless';c.mkdir()
    shutil.copy(d/'grouped/cases/6ffffefc.linked',c/'original')
    for src,log in [(k/'Reopen.lean',k/'on-42bf/reopen.log'),(k/'Original.lean',k/'decisions'),(k/'on-42bf/Reissue.lean',k/'on-42bf/twice.log'),(k/'on-42bf/Reads.lean',k/'on-42bf/reads.log')]:
        out=subprocess.check_output([sdk/'lean','-DwarningAsError=true',src],cwd=c,env=env,stderr=subprocess.STDOUT)
        assert out==log.read_bytes(),(src,out)
    for name,h in json.loads((k/'files.json').read_text()).items(): assert sha(c/name)==h,name
    print('PASS four grouped certificates; conditional cache terminal; partial role names; six standalone file/reissue controls.')
else:
    native=Path(sys.argv[4]).resolve()
    results={}
    for output in sorted((d/'grouped/outputs').iterdir()):
        name,changed=output.name.rsplit('-',1)
        text,new=('$ORIGIN/b','VER_2') if changed=='1' else ('$ORIGIN/a','foo.so')
        dest=d/'native-output'
        run(native,'--set-rpath',text,'--replace-needed','libchoice.so',new,'--output',dest,d/'grouped/cases'/name)
        assert dest.read_bytes()==output.read_bytes(),name
        results[name]=sha(dest)
    for output in sorted((d/'pathless').glob('*.cert')):
        dest=d/'native-output'
        run(native,'--replace-needed','libchoice.so','foo.so','--output',dest,output.with_suffix('.src'))
        assert dest.read_bytes()==output.read_bytes(),output
        results[output.name]=sha(dest)
    assert 'pathless-split.cert' in results
    print(json.dumps({'native':sha(native),'certified':results},indent=2))
