from paired import *
import resource,struct
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
def run(args):
 q=sp.run(args,capture_output=True,env=env,timeout=10);return [q.returncode,q.stdout.decode(errors='replace'),q.stderr.decode(errors='replace').replace(str(d),'$STAGE')]
matrix=load(o/'cuts.json.gz');src=d/'final-cases'
pkg=d/'second-location';pkg.mkdir();shutil.copyfile(src/'libpkgdep.so',pkg/'libpkgdep.so')
read="import ctypes as c,sys;print(c.CDLL(sys.argv[1]).value())"
obs={}
for n in ('common','cut96-6','cut200-6','cut208-0','cut208-6','cut32-6','cut184-6'):
 obs[n]={}
 for tag in ('original','previous','candidate','upstream'):
  if tag!='original' and matrix[n]['outcomes'][tag]['cli'][0]:continue
  f=src/(n if tag=='original' else tag+'-'+n);dest=pkg/(tag+'-'+n);shutil.copyfile(f,dest)
  obs[n][tag]=run([sys.executable,'-IS','-c',read,dest])
(pkg/'libpkgdep.so').rename(pkg/'withdrawn')
obs['withdrawn']={n:run([sys.executable,'-IS','-c',read,pkg/('candidate-'+n)]) for n in ('common','cut96-6','cut200-6','cut208-6','cut32-6')}
put('loaded.json.gz',obs)
