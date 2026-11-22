import ast,base64,gzip,hashlib,json,os,runpy,struct,subprocess as sp,sys,tarfile
from pathlib import Path
s=Path(os.environ['PATCHELF_COMPARISON_WORK']);r=Path(os.environ['PATCHELF_COMPARISON_REPOSITORY']);sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin';here=r/'research/denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/operation-retention/original-load-tail/installed-unload/prewrite';receipt=json.load(gzip.open(here/'selector-results.json.gz'));prior=runpy.run_path(str(here/'replay.py'));hashbytes=lambda b:hashlib.sha256(b).hexdigest();libz=Path(os.environ['PATCHELF_COMPARISON_LIBZ']);assert hashbytes(libz.read_bytes())==prior['SOURCE']
phase=sys.argv[1];prefix=Path(sys.argv[2]);w=s/'checks';w.mkdir(exist_ok=True)
if not(w/'bin').exists():
 tree=ast.parse((here/'selector-replay.py').read_text());node=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='fixtures');exec(compile(ast.Module(body=[node],type_ignores=[]),'existing-fixtures','exec'),globals());fixtures(w)
 data=gzip.decompress((here.parents[2]/'contexts-c623/orig160.gz').read_bytes())
 for label,kind in [('typed-dso',3),('typed-exec',2)]:
  b=bytearray(data);struct.pack_into('<H',b,16,kind);(w/'bin'/label).write_bytes(b)
 for p in(w/'bin').iterdir():p.chmod(0o755)
 (s/'Run.lean').write_text('import Patchelf.Main\n')
 for src,name in [(here.parent/'unload.c','unload'),(here/'SelectorClient.c','by-name')]:sp.run(['cc','-O2',src,'-ldl','-o',w/name],check=True)
env=os.environ|{'LEAN_PATH':str(prefix),'PATH':str(sdk)+':'+os.environ['PATH']};rows=[]
tests=[(name,'set-soname',receipt['request'])for name in receipt['inputs']]
for src in ['typed-dso','typed-exec']:
 for action in ['set-soname','add-needed','set-rpath']:tests.append((src,action,receipt['request']))
for name in ['libz.so.1.3.src','base','duplicate','named-dead','needed-alias']:
 for action in ['add-needed','set-rpath']:tests.append((name,action,receipt['request']))
for index,(name,action,text)in enumerate(tests):
 inp=w/'bin'/name;before=inp.read_bytes();out=w/f'{phase}-{index}';out.write_bytes(b'sentinel');out.chmod(0o751);st=out.stat();a=['--'+action,text,'--output',str(out),str(inp)];p=sp.run(([prefix,*a] if phase=='native' else [sdk/'lean','--run',s/'Run.lean',*a]),env=env,capture_output=True,timeout=90);assert inp.read_bytes()==before;assert out.stat().st_mode&0o777==0o751
 row={'source':name,'action':action,'input':hashbytes(before),'rc':p.returncode,'stdout':p.stdout.decode(),'stderr':p.stderr.decode().replace(str(w),'$WORK').strip(),'output':hashbytes(out.read_bytes()),'bytes':out.stat().st_size}
 if p.returncode:assert out.read_bytes()==b'sentinel'and out.stat().st_mtime_ns==st.st_mtime_ns
 elif name=='libz.so.1.3.src'and action=='set-soname':
  assert prior['debuglink'](before)==prior['debuglink'](out.read_bytes());q=sp.run([w/'unload',out],capture_output=True,text=True,check=True);row['unload']=q.stdout.strip();assert row['unload']=='1.3 cbf43926 0000000000000000 1';q=sp.run([w/'by-name',out,text],capture_output=True,text=True,check=True);row['byName']=q.stdout.strip();assert row['byName']=='same linked object = 1'
 rows.append(row);print(phase,name,action,p.returncode,flush=True)
(s/f'{phase}.json').write_text(json.dumps(rows,indent=2)+'\n')
if phase=='candidate':
 old=json.loads((s/'baseline.json').read_text());assert len(old)==len(rows);diff=[]
 for a,b in zip(old,rows):
  if a!=b:diff.append({'before':a,'after':b})
  if a['rc']==0:assert a==b,('lost/changed previous success',a,b)
  if a['action']!='set-soname':assert a==b,('other action changed',a,b)
 gains=[x['after']['source']for x in diff if x['before']['rc']!=0 and x['after']['rc']==0];assert set(gains)=={'cap128','cap256','cap257','libz.so.1.3.src'},gains
 (s/'preflight-comparison.json').write_text(json.dumps({'cases':len(rows),'diff':diff,'gains':gains,'previousSuccessesExact':sum(x['rc']==0 for x in old)},indent=2)+'\n')

if phase=='native':
 expected=json.loads((s/'candidate.json').read_text());assert rows==expected,(rows,expected);print('Native30 exact VM',flush=True)
