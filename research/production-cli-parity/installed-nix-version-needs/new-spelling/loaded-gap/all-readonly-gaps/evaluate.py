"""Compare a genuine Nix executable with all unowned first read-only LOAD bytes marked."""
import argparse, hashlib, json, os, re, subprocess
from pathlib import Path
from gaps import generate

def sha(path):
    with path.open('rb') as stream: return hashlib.file_digest(stream,'sha256').hexdigest()
def run(argv,**kw):
    return subprocess.run(argv,check=True,capture_output=True,**kw)
p=argparse.ArgumentParser(description=__doc__)
for k in ['cli','request','prior','current','scanner','provider','out']:
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
g=generate(a.cli,out)
source=out/'marked'
original=a.cli.read_bytes()
marked=source.read_bytes()
srcsha=sha(a.cli)
assert srcsha=='099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d'
assert sha(a.request)=='c36837d1324ee97990091d801d159e5ca04991f9dd750273af7f709ed1085d32'
assert sha(a.prior)=='76c10cf5219a1c637aa82ff7b430f189650d4949c71b882e60269f628d86167e'
assert sha(a.current)=='e1d4274c441769fadd547ce42a2f606bfb522b82380b3e8dfb856adc6c695efa'
assert sha(a.scanner)=='059d1ed350b1cbd9ac494d9528ad6c9be05c223a1f1b1f73fdf6a3430f6a338e'
report={'geometry':g,'source':srcsha,'marked':sha(source),'neighbor':sha(out/'neighbor'),'scanner':sha(a.scanner),'cases':{}}
probe=lambda f:run([a.scanner,f,a.provider.parts[3]]).stdout.decode().strip()
def client(f,folder):
    f.chmod(0o755)
    env=os.environ.copy()
    for key in ['LD_LIBRARY_PATH','LD_AUDIT','LD_PRELOAD','NIX_PATH','NIX_REMOTE','NIX_CONFIG','NIX_USER_CONF_FILES','NIX_CONF_DIR']:
        env.pop(key,None)
    env.update(HOME=str(folder),LD_DEBUG='libs',NIX_USER_CONF_FILES='/dev/null',NIX_CONF_DIR=str(folder/'no-config'))
    r=run([f,'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json'],env=env)
    calls=[x.strip() for x in re.findall(r'calling init: ([^\n]+)',r.stderr.decode()) if x.strip().endswith('/'+a.provider.name)]
    return dict(exit=r.returncode,store=json.loads(r.stdout),provider_at_origin=any('/providers/' in x for x in calls),provider_in_store=any(x==str(a.provider) for x in calls))
report['source_scan']=probe(source)
report['source_client']=client(source,out)
for tag,exe in [('9e',a.prior),('d18',a.current)]:
    folder=out/tag
    folder.mkdir()
    (folder/'providers').mkdir()
    (folder/'providers'/a.provider.name).symlink_to(a.provider)
    dst=folder/'nix'
    req=a.request.read_text()
    result=run([exe,'--set-rpath',req,'--output',dst,source])
    values=dst.read_bytes()
    marks=lambda b:[b[lo:hi].hex() for lo,hi in g['gaps']]
    touched=sum(x!=y for x,y in zip(marked,values))
    report['cases'][tag]=dict(executable=sha(exe),exit=result.returncode,output=sha(dst),size=len(values),changed_in_common_prefix=touched,
      src_marks=marks(marked),out_marks=marks(values),saved_all=marks(marked)==marks(values),
      native=client(dst,folder),scanner_found=probe(dst),requested_path=run([exe,'--print-rpath',dst]).stdout.rstrip(b'\n')==req.encode())
assert report['source_scan'] and report['source_client']['store']['trusted']
c=report['cases']['d18']
assert c['saved_all'] and c['requested_path'] and c['native']['provider_at_origin'] and not c['scanner_found']
expected=json.loads((Path(__file__).resolve().parent/'observations.json').read_bytes())
# JSON serializes the generated intervals as arrays.
assert json.loads(json.dumps(report)) == expected
(out/'result.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
