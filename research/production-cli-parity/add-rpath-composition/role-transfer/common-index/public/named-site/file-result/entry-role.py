"""Vary the ELF entry of a working three-pool DSO while using it through dlopen."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "normal-native-8d616f014" / "three-fixtures.tar.gz"
ENV = {"PATH":os.defpath,"LC_ALL":"C"}

def sha(b):
    return hashlib.sha256(b).hexdigest()

def probe(lib):
    p = subprocess.run([sys.executable,"-IS","-c","import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())",lib],
                       capture_output=True,text=True,env=ENV,timeout=15)
    return [p.returncode,p.stdout.strip()]

def compare(executables, move=False):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    result={}
    with tempfile.TemporaryDirectory(prefix="elf-entry-role-") as td:
        t=Path(td)
        with tarfile.open(ARCHIVE) as archive:
            data=archive.extractfile("source").read()
            expected=archive.extractfile("out54").read()
            (t/"libpkgdep.so").write_bytes(archive.extractfile("libpkgdep.so").read())
        assert sha(data)=="c2cd37cb7af3c41675941c66ae99e03cbce09187907b1aabd4713d6011bc51fb"
        raw=t/"original"
        raw.write_bytes(data)
        symbols=subprocess.check_output(["readelf","-W","--dyn-syms",raw],env=ENV,text=True)
        value,=[int(line.split()[1],16) for line in symbols.splitlines() if line.split()[-1:]==["value"]]
        assert int.from_bytes(data[24:32],"little")==0 and value==672
        for entry in (0,value,1):
            key=str(entry)
            def with_entry(b):
                return b[:24]+entry.to_bytes(8,"little")+b[32:]
            source=t/("source"+key)
            source.write_bytes(with_entry(data))
            info={"source":sha(source.read_bytes()),"source_call":probe(source),
                  "expected":sha(with_entry(expected)),"editors":{}}
            assert info["source_call"]==[0,"37"]
            for name,exe in executables.items():
                out=t/(name+key)
                sentinel=b"keep this destination"
                out.write_bytes(sentinel)
                out.chmod(0o640)
                old=out.stat()
                edit=subprocess.run([exe,"--add-rpath","x","--output",out,source],env=ENV,capture_output=True,text=True,timeout=20)
                rec={"status":edit.returncode,"diagnostic":edit.stderr.strip()}
                if edit.returncode:
                    now=out.stat()
                    rec["unchanged"]=(out.read_bytes()==sentinel and
                        (old.st_ino,old.st_mode,old.st_mtime_ns)==(now.st_ino,now.st_mode,now.st_mtime_ns))
                    assert rec["unchanged"]
                else:
                    rec.update(output=sha(out.read_bytes()),call=probe(out))
                    if move and rec["call"] == [0,"37"]:
                        pkg=t/"prepared"
                        pkg.mkdir()
                        shutil.copyfile(t/"libpkgdep.so",pkg/"libpkgdep.so")
                        out.rename(pkg/"libexample.so")
                        moved=t/(name+key+"-relocated")
                        pkg.rename(moved)
                        rec["moved_call"]=probe(moved/"libexample.so")
                        (moved/"libpkgdep.so").rename(moved/"withdrawn")
                        chk=subprocess.run([sys.executable,"-IS","-c","import ctypes,sys; ctypes.CDLL(sys.argv[1])",moved/"libexample.so"],
                                           env=ENV,capture_output=True,text=True,timeout=15)
                        rec["missing_provider"]=chk.returncode!=0 and "libpkgdep.so: cannot open shared object file" in chk.stderr
                        assert rec["moved_call"]==[0,"37"] and rec["missing_provider"]
                info["editors"][name]=rec
            assert source.read_bytes()==with_entry(data)
            result[key]=info
    return result

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor",nargs="+",metavar="NAME=PATH")
    parser.add_argument("--move",action="store_true",help="Move successful packages and test again with their provider withdrawn")
    args=parser.parse_args()
    editors=dict(arg.split("=",1) for arg in args.editor)
    print(json.dumps(compare(editors,args.move),indent=2))
