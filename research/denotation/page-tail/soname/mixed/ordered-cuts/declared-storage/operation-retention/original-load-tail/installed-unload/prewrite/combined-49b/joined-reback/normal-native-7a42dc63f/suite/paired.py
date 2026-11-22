from pathlib import Path
import gzip,hashlib,json,subprocess as sp,sys,time,os,shutil,tempfile
d=Path(__file__).resolve().parent;r=Path.home()/'Packages/patchelf-lean-rebased';cov=r/'research/production-cli-parity/dual-path-provider/package-contract/all-runpaths/stored-index/shared-realization/fitting/ordinary/coverage';anchor=r/'research/denotation/page-tail/soname/mixed/ordered-cuts';g=anchor/'declared-storage';prior=g/'normal-native-d11194a45/suite';prev=anchor/'normal-native-92d3438f4/suite';study=g/'operation-retention/installed-add';o=d/'out';ed=d/'candidate';selected=d/'selected';stage=d/'kit';h=lambda b:hashlib.sha256(b).hexdigest()
sys.dont_write_bytecode=True;sys.path.insert(0,str(cov/'product-suite'));import suite,corpus,replay as kit
def load(f):return json.loads(gzip.decompress(f.read_bytes()) if f.suffix=='.gz' else f.read_bytes())
def put(name,x):
 a=json.dumps(x,sort_keys=True,indent=1).encode()+b'\n';(o/name).write_bytes(gzip.compress(a,mtime=0) if name.endswith('.gz') else a)
def named():
 base=load(prev/'suite.json.gz');rt=(d/'rev').read_text().strip();kit.FIXTURES.mkdir();kit.ZSH.mkdir()
 try:
  kit.prepare(stage,r,rt);code=(cov/'product-suite/suite.py').read_text();mark='    assert digest(editor)==expected_sha';assert code.count(mark)==1
  ns={'__name__':'paired','PREVIOUS':base};exec(compile(code.replace(mark,'    baseline=PREVIOUS\n'+mark),'suites','exec'),ns);ns['BASE']=base['source'];x=ns['suite'](stage,r,ed,rt,suite.digest(ed));put('suite.json.gz',x)
  for n,v in x['local'].items():
   if v=='FAIL':shutil.copyfile(stage/'local/lean/tests/scratch'/(n+'.log'),o/(n+'.log'))
  for n,v in x['official'].items():
   if v not in (0,77) and (stage/'out'/(n+'.log')).exists():shutil.copyfile(stage/'out'/(n+'.log'),o/(n+'.log'))
 finally:shutil.rmtree(kit.FIXTURES);shutil.rmtree(kit.ZSH)
def rpath():
 f=d/'rpath.json';corpus.main(cov,ed,kit.REFERENCE,suite.digest(ed),f);put('rpath.json.gz',load(f))
def archive():
 sha=suite.digest(ed);f=Path.home()/'.cache/patchelf-research/verified-native'/sha/'patchelf.zst';f.parent.mkdir(exist_ok=True)
 if not f.exists():
  with tempfile.NamedTemporaryFile(dir=f.parent) as w:sp.run(['zstd','-q','-8','-c',ed],stdout=w,check=True);w.flush();os.link(w.name,f)
 with sp.Popen(['zstd','-qdc',f],stdout=sp.PIPE) as p:assert hashlib.file_digest(p.stdout,'sha256').hexdigest()==sha and p.wait()==0
 put('archive.json',dict(native=sha,compressed=suite.digest(f),size=f.stat().st_size))
if __name__=='__main__':
 name=sys.argv[1];now=time.monotonic();globals()[name]();(d/(name+'.seconds')).write_text(str(round(time.monotonic()-now,3)))

