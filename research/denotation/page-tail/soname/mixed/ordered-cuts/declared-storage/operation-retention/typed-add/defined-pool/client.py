from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys,tempfile
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
d=Path(sys.argv[1]);a=json.loads((d/'cases.json').read_bytes())
study=Path(__file__).resolve().parents[2]
reader=study/'original-load-tail/open-image.py'
out={}
for i,src in a.items():
 src=Path(src);so=re.search(r'\(SONAME\).*?\[([^\]]+)\]',subprocess.check_output(['readelf','-Wd',src],text=True))[1]
 with tempfile.TemporaryDirectory(dir=d) as t:
  p=Path(t);before=p/'before';before.mkdir();b=before/'bin';lib=before/'lib';b.mkdir();lib.mkdir();exe=b/'client'
  mode={'12':'GCC','36':'FFI','37':'ZLIB','40':'UUID'}[i]
  cmd=['cc','-D'+mode,'-I'+os.environ.get('FFI_INCLUDE',str(Path.home()/'.mamba/envs/handheld/include')),d/'role-client.c','-o',exe,'-Wl,--no-as-needed',src,'-Wl,-rpath,$ORIGIN/../lib','-ldl']
  subprocess.run(cmd,check=True)
  move=p/'after';before.rename(move);exe=move/'bin/client';lib=move/'lib';result={}
  for label,path in [('src',src),('selected',d/(i+'-selected')),('upstream',d/(i+'-upstream')),('masked',d/(i+'.masked.out')),('candidate',d/(i+'.public'))]:
   if not path.exists():continue
   dest=lib/so;shutil.copyfile(path,dest);env=dict(os.environ);env.pop('LD_LIBRARY_PATH',None)
   s=subprocess.run([exe],env=env,capture_output=True,text=True)
   body=s.stdout.splitlines()
   resolved=bool(body) and Path(body[-1]).resolve()==dest.resolve()
   if label in ('src','upstream','masked','candidate'):assert s.returncode==0 and resolved,(i,label,s.returncode,s.stdout,s.stderr)
   addr,count={'12':(196616,456),'36':(131148,1164),'37':(196616,8),'40':(131084,60)}[i]
   probe=subprocess.run([sys.executable,reader,dest,str(addr),str(count)],capture_output=True,text=True)
   mem=bytes.fromhex(probe.stdout) if probe.returncode==0 else b''
   result[label]={'sha':hashlib.sha256(dest.read_bytes()).hexdigest(),'process':body[:-1],'exit':s.returncode,'loadExit':probe.returncode,'subjectResolvedInsideRelocatedPackage':resolved,'wholeOriginalSpan':hashlib.sha256(mem).hexdigest(),'first64':mem[:64].hex(),'nonzero':sum(bool(x) for x in mem)}
  out[i]=result
(d/'clients.json').write_text(json.dumps(out,indent=2));print({k:{t:v['nonzero'] for t,v in x.items()} for k,x in out.items()})
