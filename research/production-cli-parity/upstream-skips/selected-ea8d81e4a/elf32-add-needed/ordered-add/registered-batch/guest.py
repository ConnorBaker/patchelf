import json,os,shutil,subprocess,sys,tempfile,hashlib
from pathlib import Path
files,out,providers,qemu,lib=map(lambda x:Path(x).resolve(),sys.argv[1:])
cases=[]
with tempfile.TemporaryDirectory() as td:
    work=Path(td)/"moved package"; work.mkdir()
    for eager in [False,True]:
        env={"LC_ALL":"C","PATH":os.defpath}
        if eager:env["LD_BIND_NOW"]="1"
        for withdrawn in ["","libfoo.so","libbar.so"]:
            for so in ["libfoo.so","libbar.so"]:
                (work/so).unlink(missing_ok=True)
                if so!=withdrawn: shutil.copyfile(providers/so,work/so)
            for stem in ["client","stripped"]:
                for action in ["source","one","pair","reverse","compact","sparse"]:
                    src=files/stem if action=="source" else out/(stem+"-"+action)
                    if not src.exists():
                        assert (stem,action)==("client","compact");continue
                    target=work/"app";shutil.copyfile(src,target);target.chmod(0o755)
                    r=subprocess.run([qemu,lib/"ld-linux.so.2","--inhibit-cache","--library-path",f"{work}:{lib}",target],env=env,text=True,capture_output=True,timeout=10)
                    names={"source":"","one":"libfoo.so "}.get(action,"libbar.so libfoo.so ")+"libc.so.6"
                    if withdrawn and action!="source": assert r.returncode==127 and withdrawn in r.stderr,(target,action,r)
                    else: assert (r.returncode,r.stdout)==(0,f"_DYNAMIC {names}\nPT_DYNAMIC {names}\n"),(target,action,r)
                    cases.append((stem,action,eager,withdrawn,r.returncode,r.stdout,hashlib.sha256(target.read_bytes()).hexdigest()))
print(json.dumps(cases))
