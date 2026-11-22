"""Execute the two frozen full commands and the package's relocatable provider."""
import gzip
import hashlib
import os
from pathlib import Path
import struct
import subprocess as sp
from cases import image, NEEDED_WORD, PATH_WORD

def digest(data):
    return hashlib.sha256(data).hexdigest()

def fixtures(repo, root):
    here = repo / "research/dynamic-path-window/insertion/placement/comparison/packaging-runpath-sequence/role-operands/fixtures"
    original = gzip.decompress((here/"caller.gz").read_bytes())
    provider = gzip.decompress((here/"libboth.so.gz").read_bytes())
    assert digest(provider)=="b4966caadc2dc146fb5189beb560aec09f3a418030cc897857048e2077b98e89"
    (root/"libboth.so").write_bytes(provider)
    os.link(root/"libboth.so",root/"libboth.so:x")
    for name in ("split","both","none","watch","strict"):
        (root/name).write_bytes(image(original,name))

def loader(path):
    run = sp.run(["/lib/ld-linux-aarch64.so.1","--inhibit-cache","--library-path",path.parent,path],env={},capture_output=True)
    assert run.returncode==11 and not run.stdout and not run.stderr

def experiment(editor, root):
    assert digest(editor.read_bytes())=="fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8"
    results={}
    for name,add,replace in [("split",456,456),("both",224,224),("none",None,None),("watch",456,224),("strict",None,224)]:
        src=root/name
        original=src.read_bytes()
        row={"source":digest(original)}
        loader(src)
        for op,index,args,at in [
            ("add",add,["--add-rpath","x"],PATH_WORD),
            ("replace",replace,["--replace-needed","libboth.so","libboth.so:x","--replace-needed","libother.so","libother.so:x"],NEEDED_WORD)]:
            dst=root/(name+"."+op)
            dst.write_bytes(b"KEEP\n")
            cmd=sp.run([editor,*args,"--output",dst,src],capture_output=True)
            data=dst.read_bytes()
            assert not cmd.stdout and src.read_bytes()==original
            if index is None:
                assert cmd.returncode==1 and data==b"KEEP\n"
            else:
                expected=bytearray(original)
                struct.pack_into("<Q",expected,at,index)
                assert cmd.returncode==0 and not cmd.stderr and data==expected
                loader(dst)
            row[op]={"exit":cmd.returncode,"stderr":cmd.stderr.decode(),"dest":digest(data)}
        results[name]=row
    return results
