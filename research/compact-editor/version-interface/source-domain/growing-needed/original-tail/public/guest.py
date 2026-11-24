"""Run the registered compound request, its published import and provider withdrawal."""
from pathlib import Path
import hashlib,subprocess,tempfile,sys,json,shutil
cases,native=map(Path,sys.argv[1:]);h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix="registered-wheel-",dir=cases.parent) as root:
    root=Path(root); provider=root/'librelocanswer.so.1'; versions=root/'versions'
    versions.write_text('RELOC_1 { global: relocanswer; local: *; };\n')
    subprocess.run(['cc','-fuse-ld=bfd','-fPIC','-shared','-Wl,-soname,librelocanswer.so.1','-o',provider,
        '-x','c','-',f'-Wl,--version-script={versions}','-Wl,--build-id=none'],input=b'int relocanswer(void){return 73;}',check=True)
    buildhash=h(provider)
    for tag in ['default-fresh','single-fresh']:
        d=cases/tag; new=(d/'new').read_text(); path=(d/'path').read_text()
        assert buildhash.startswith(new.split('-')[1].split('.')[0])
        move=root/tag; (move/'relocprobe').mkdir(parents=True); (move/'relocprobe.libs').mkdir()
        dest=move/'relocprobe/engine.so';soname=move/'relocprobe.libs'/new
        shutil.copyfile(d/'original.so',dest);shutil.copyfile(provider,soname)
        cmd=[native,'--replace-needed','librelocanswer.so.1',new,'--force-rpath','--set-rpath',path,dest]
        run=subprocess.run(cmd,capture_output=True,check=True);assert run.stdout==run.stderr==b'' and dest.read_bytes()==(d/'seq.so').read_bytes()
        subprocess.run([native,'--set-soname',new,soname],check=True)
        def invoke():return subprocess.run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).answer())',dest],capture_output=True)
        got=invoke();assert got.returncode==0 and got.stdout==b'73\n'
        soname.rename(move/'withdrawn')
        missing=invoke();assert missing.returncode!=0 and new.encode() in missing.stderr
        print(json.dumps({'case':tag,'ordinary':h(native),'donor':buildhash,'original':h(d/'original.so'),'output':h(dest),
           'stdout':run.stdout.decode(),'stderr':run.stderr.decode(),'call':73,'withdrawn_error':missing.stderr.decode().splitlines()[-1]}))
