"""Path-file actions on four ordinary linker-produced package roots."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, os, re, subprocess, sys

def run(*argv,check=True):
    return subprocess.run(argv,capture_output=True,check=check)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def tags(path):
    text=run("readelf","-dW",path).stdout.decode()
    return re.findall(r'\((RPATH|RUNPATH)\).*?\[(.*?)\]',text)

def matrix(tools):
    result=[]
    with TemporaryDirectory() as tmp:
        work=Path(tmp); c=work/"lib.c"
        c.write_text("#include <stdlib.h>\nint value(char const *p){return atoi(p);}\n")
        for name,flags in [("absent",[]),("empty",["-Wl,-rpath,"]),("empty-legacy",["-Wl,--disable-new-dtags,-rpath,"]),("retiring",["-Wl,-rpath,/unavailable-path-reference"])]:
            src=work/"original.so"
            run("cc","-shared","-fPIC","-fuse-ld=bfd",c,*flags,"-o",src)
            original=src.read_bytes()
            source_tags=tags(src)
            for op,argv in [("set-empty",["--set-rpath",""]),("first-add-empty",["--add-rpath",""]),("remove",["--remove-rpath"]),
                            ("shrink",["--shrink-rpath"]),("forced-shrink",["--force-rpath","--shrink-rpath"]),
                            ("priority",["--shrink-rpath","--remove-rpath","--set-rpath","/lower-priority"])]:
                results={}
                for role,tool in tools:
                    output=work/"edited.so";output.write_bytes(original)
                    os.utime(output,ns=(1000000000000000000,1000000000000000000))
                    r=run(tool,"--no-clobber-old-sections",*argv,output,check=False)
                    data=output.read_bytes(); selected=tags(output)
                    result_value=run(sys.executable,"-c","import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value(b'37'))",output)
                    assert result_value.stdout==b"37\n"
                    results[role]=[r.returncode,r.stdout.decode(),r.stderr.decode(),sha(data),selected,output.stat().st_mtime_ns!=1000000000000000000]
                assert results["checked"]==results["compact"],(name,op,results)
                if op in ("set-empty","first-add-empty"):assert results["prior"]==results["compact"],(name,op)
                if op in ("remove","shrink","forced-shrink","priority"):
                    assert results["cpp"][0]==results["compact"][0]==0 and results["cpp"][4:]==results["compact"][4:],(name,op,results)
                result.append(dict(source=name,original=sha(original),tags=source_tags,operation=op,results=results))
    return result

if __name__=="__main__":
    names=["cpp","prior","checked","compact"]
    print(json.dumps(matrix(list(zip(names,sys.argv[1:],strict=True))),separators=(",",":")))
