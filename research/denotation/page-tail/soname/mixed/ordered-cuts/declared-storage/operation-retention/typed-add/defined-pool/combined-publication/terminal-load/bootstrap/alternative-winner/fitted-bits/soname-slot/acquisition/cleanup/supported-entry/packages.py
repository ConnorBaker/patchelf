"""Compare actual package outputs with the previous independently registered Nix files."""
import gzip,hashlib,json,os,runpy,subprocess,sys,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
R=next(p for p in P.parents if p.name=='research').parent
def run(sdk,lib,w):
    env=os.environ|{'LEAN_PATH':str(lib),'PATH':str(sdk)+':'+os.environ['PATH']}
    fn=runpy.run_path(str(P.parent/'packages.py'))['go']
    fn.__globals__['R']=P/'EntryWord.lean'
    os.environ['PATH']=env['PATH']
    rows={'bash-entry':fn(lib,w,'bash',None)}
    nixdir=P.parents[3]/'nix-reference'
    subprocess.run([sys.executable,'-B',nixdir/'make.py',w],cwd=R,check=True,stdout=subprocess.DEVNULL)
    geom=json.loads((w/'geometry.json').read_text())
    reference=json.loads(gzip.decompress((P.parent/'choice/registered.json.gz').read_bytes()))
    for profile,g in geom.items():
        src=w/(profile+'.so')
        for enrolled in ['both','none']:
            dest=w/'fresh';dest.write_bytes(b'sentinel')
            p=subprocess.run([sdk/'lean','--run',P/'Package.lean',src,dest,str(g['va']),enrolled],cwd=w,env=env,capture_output=True,text=True,timeout=120)
            b=dest.read_bytes();key=profile+'/'+enrolled;rows[key]={'status':p.returncode,'stderr':p.stderr.strip()}
            if p.returncode:
                assert b==b'sentinel'
            else:
                known=reference[f'{profile}/stored/normal/none']
                sha=hashlib.sha256(b).hexdigest();assert sha==known['sha256']
                rows[key].update(sha=sha,previousNixRegistration=known['libseccomp'])
    return rows
if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='entry-package-') as d:
        print(json.dumps(run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(d)),indent=2))
