import hashlib,json,os,shutil,subprocess,tempfile,sys
from pathlib import Path
here=Path(__file__).resolve().parent
lean,product,fixtures,old_provider,new_provider,qemu,sysroot=map(Path,sys.argv[1:])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='ordinary-provider-') as d:
 p=Path(d); rows=[]
 def guest(src,expected):
  out=[]
  for eager in [False,True]:
   for held in [True,False]:
    path=p/'moved'/'a'; path.mkdir(parents=True,exist_ok=True)
    def install(binary,name):
     if binary:shutil.copy2(binary,path/name)
     elif (path/name).exists():(path/name).unlink()
    install(old_provider,'libchoice.so');install(new_provider if held else None,'foo.so')
    app=path.parent/'app';shutil.copy2(src,app);app.chmod(0o755)
    env=dict(os.environ);env.pop('LD_LIBRARY_PATH',None)
    if eager:env['LD_BIND_NOW']='1'
    elif 'LD_BIND_NOW' in env:del env['LD_BIND_NOW']
    z=subprocess.run([qemu,'-L',sysroot,app],env=env,capture_output=True)
    assert z.returncode==(expected if held or expected==35 else 127),(src,eager,held,z.returncode,z.stderr)
    out.append(z.returncode)
  return out
 for key in ['split-index','split-stored']:
  src=fixtures/key;h=sha(src);orig=guest(src,35)
  for path in [[],['--set-rpath','$ORIGIN/a']]:
   dst=p/'dest';dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
   args=path+['--replace-needed','libchoice.so','foo.so','--output',str(dst),str(src)]
   z=subprocess.run([lean,'--run',here/'Normal.lean',*args],env={**os.environ,'LEAN_PATH':str(product)},capture_output=True,check=True)
   assert sha(src)==h and dst.stat().st_mode & 0o777 == 0o640
   reader=subprocess.run([lean,"--run",here/"FileReadings.lean",src,dst],env={**os.environ,"LEAN_PATH":str(product)},capture_output=True,text=True,check=True)
   rows.append([key,path,h,sha(dst),orig,guest(dst,88),z.stdout.decode(),z.stderr.decode(),reader.stdout.splitlines()])
 print(json.dumps(rows,indent=2))
