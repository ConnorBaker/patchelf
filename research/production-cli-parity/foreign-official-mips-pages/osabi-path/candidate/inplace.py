"""Check unchanged and changed in-place file behavior on the literal flag handler."""
import gzip, json, os, subprocess, sys, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
source=gzip.decompress((here.parents[1]/'mode-only/native-799efe3a/fixtures/free.elf.gz').read_bytes())
stamp=1_700_000_000_000_000_000
with tempfile.TemporaryDirectory(prefix='osabi-inplace-') as tmp:
    work=Path(tmp)
    result={}
    for key,flags in [
        ('identity',['--force-rpath','--set-os-abi','sysv','--set-rpath','/nonexistent']),
        ('changed',['--set-os-abi','linux','--set-rpath','.']),
        ('invalid',['--set-os-abi','unknown-abi','--set-rpath','.'])]:
        path=work/'program';path.write_bytes(source);path.chmod(0o751)
        os.utime(path,ns=(stamp,stamp));before=path.stat()
        args=[*flags,str(path)]
        if len(sys.argv)>2:
            manifest=work/'args';manifest.write_text('\t'.join([key,*args])+'\n')
            r=subprocess.run([sys.argv[1],'--run',here/'Batch.lean',manifest],env=dict(os.environ,LEAN_PATH=sys.argv[2]),capture_output=True,text=True,check=True)
            status=int(r.stdout.split('STATUS ')[-1])
        else:
            r=subprocess.run([sys.argv[1],*args],capture_output=True);status=r.returncode
        after=path.stat()
        same=path.read_bytes()==source
        assert before.st_mode==after.st_mode and before.st_ino==after.st_ino
        result[key]=(status,same,before.st_mtime_ns==after.st_mtime_ns)
    assert result=={'identity':(0,True,True),'changed':(0,False,False),'invalid':(1,True,True)}
    print(json.dumps(result))
