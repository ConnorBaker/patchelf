import os, shutil, subprocess as sp, sys, tempfile
from pathlib import Path
files,qemu,lib=map(lambda x:Path(x).resolve(),sys.argv[1:])
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    for eager in [False,True]:
        env={"LC_ALL":"C","PATH":os.defpath}
        if eager: env["LD_BIND_NOW"]="1"
        for withdrawn in ["","libfoo.so","libbar.so"]:
            for so in ["libfoo.so","libbar.so"]:
                (p/so).unlink(missing_ok=True)
                if so!=withdrawn: shutil.copy(files/"inputs"/so,p/so)
            for stem in ["client","stripped"]:
                for edited in [False,True]:
                    f=files/(stem+("-elected" if edited else ""))
                    r=sp.run([qemu,lib/"ld-linux.so.2","--inhibit-cache","--library-path",f"{p}:{lib}",f],env=env,text=True,capture_output=True,timeout=10)
                    names=("libfoo.so " if edited else "")+"libc.so.6"
                    if withdrawn and edited: assert r.returncode==127 and withdrawn in r.stderr,(f,r)
                    else: assert (r.returncode,r.stdout)==(0,f"_DYNAMIC {names}\nPT_DYNAMIC {names}\n"),(f,r)
print("24 original/edited, lazy/eager and provider-withdrawal guest executions passed")
