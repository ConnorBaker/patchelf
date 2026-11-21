from pathlib import Path
import json,sys,gzip,tarfile,tempfile,hashlib,subprocess,os
root,parent,lean=map(Path,sys.argv[1:])
h=lambda x:hashlib.sha256(x).hexdigest()
with tempfile.TemporaryDirectory() as area:
 d=Path(area)
 with tarfile.open(parent/'sources.tar.gz') as tar:tar.extractall(d,filter='data')
 db=json.loads(gzip.decompress((parent/'results.json.gz').read_bytes()))
 (d/'Invoke.lean').write_text('import Patchelf.Main\n')
 result={}
 for t in ['base','new']:
  out=d/t;out.mkdir()
  env=dict(os.environ,LEAN_PATH=str(root/t))
  mf=d/'manifest'
  mf.write_text(''.join('\t'.join([str(d/f),k,*a])+'\n' for f,k,*a in db['commands']))
  for _,key,*_ in db['commands']:(out/key).write_bytes(b'SENTINEL')
  p=subprocess.run([lean,parent/'Batch.lean'],capture_output=True,env=dict(env,COMPARISON_OUTPUT=str(out),COMPARISON_MANIFEST=str(mf)))
  assert p.returncode==0,p.stderr
  for _,k,*_ in db['commands']:assert h((out/k).read_bytes())==db['lower'][k]['sha256'],(t,k)
  edge={}
  for name,src,flags in [('blocked','blocked',['--print-rpath','--print-needed','--remove-needed','libfoo.so']),('cache','marked-cache',['--print-needed','--remove-needed','libfoo.so']),('identity','marked-cache',['--print-needed','--remove-needed','absent']),('prior','add-needed-anchor.2',['--print-rpath','--remove-rpath']),('absent','missing-file',['--print-needed','--remove-needed','foo']),('replace','different',['--print-needed','--replace-needed','libfoo.so','libbar.so']),('mixed','different',['--remove-needed','libfoo.so','--add-needed','libfoo.so'])]:
   dst=out/'file';dst.write_bytes(b'SENTINEL')
   proc=subprocess.run([lean,'--run',d/'Invoke.lean',*flags,'--output',dst,d/src],env=env,capture_output=True)
   edge[name]=dict(status=proc.returncode,stdout=proc.stdout.decode('utf8','replace'),stderr=proc.stderr.decode('utf8','replace').replace(str(d),'TMP'),destination=h(dst.read_bytes()))
  result[t]=dict(statuses=h(p.stdout),err=h(p.stderr),edge=edge)
 assert result['base']==result['new'],result
 assert result['new']['edge']['blocked']['status']==1 and 'libfoo.so' in result['new']['edge']['blocked']['stdout']
 print(json.dumps(result['new'],indent=2))
