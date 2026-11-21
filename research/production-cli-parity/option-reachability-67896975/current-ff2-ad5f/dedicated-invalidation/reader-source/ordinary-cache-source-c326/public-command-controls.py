from pathlib import Path
import os,subprocess,hashlib,json
D=Path(__file__).resolve().parent;P=D.parent/'role-transport';B=D.parent
sdk=Path('/tmp/patchelf-lean-toolchains/lean-4.29.1-linux_aarch64/bin')
env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,[D/'lib',P,P/'lib'])))
F=D/'command-controls';F.mkdir(exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest();rows=[]
for name in ['cpp-cache','alias-1.so','alias-0.so','version-alias.so']:
 for debug in [False,True]:
  root=F/(name+('-debug'if debug else '-plain'));root.mkdir()
  src=(B/name).read_bytes();(root/'INPUT').write_bytes(src);(root/'INPUT').chmod(0o755)
  (root/'OUT').write_bytes(b'SENTINEL');(root/'OUT').chmod(0o640)
  args=[str(sdk/'lean'),'--run',str(D/'source/ActualCommand.lean')]+(['debug']if debug else[])
  r=subprocess.run(args,cwd=root,env=env,capture_output=True)
  out=(root/'OUT').read_bytes();positive=name in ['cpp-cache','alias-1.so']
  assert (r.returncode==0)==positive,(name,debug,r.stderr)
  assert (out!=b'SENTINEL')==positive
  assert (root/'OUT').stat().st_mode&0o777==0o640
  assert (root/'INPUT').read_bytes()==src
  if name=='cpp-cache':assert out==(B/'dedicated-changed.out').read_bytes()
  rows.append(dict(source=name,debug=debug,sourceSHA=sha(src),outputSHA=sha(out),rc=r.returncode,sentinel=out==b'SENTINEL',mode='0640',stderr=r.stderr.decode()))
for debug in [False,True]:
 root=F/('noop-debug'if debug else'noop-plain');root.mkdir();src=(B/'cpp-cache').read_bytes();(root/'INPUT').write_bytes(src)
 args=[str(sdk/'lean'),'--run',str(D/'source/ActualArgs.lean'),'--remove-needed','absent.so','--output','OUT']+(['--debug']if debug else[])+['INPUT']
 r=subprocess.run(args,cwd=root,env=env,capture_output=True);assert r.returncode==0,(debug,r.stderr)
 out=(root/'OUT').read_bytes();assert out==src
 rows.append(dict(source='cpp-cache',request='absent.so',debug=debug,rc=0,identity=True,sourceSHA=sha(src),outputSHA=sha(out)))
(F/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(rows,indent=2))
