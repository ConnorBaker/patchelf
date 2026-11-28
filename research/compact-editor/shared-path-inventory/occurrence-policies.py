"""Replay the selected setters and the occurrence inverse on three existing GNU fixtures."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(ROOT/"theory/tests"))
import path_policy as path
import needed_version as version


def compare(mode, src, ordinary):
    base = src.with_suffix(".comparison")
    subprocess.run(["lake","env","lean","-DwarningAsError=true","--run",HERE/"OccurrencePolicies.lean",
                    mode,src,ordinary,base],cwd=ROOT/"theory",check=True)
    return [base.with_name(base.name+"-"+kind) for kind in ("resident","window","unframed")]


def run(work):
    store_hash = path.STORE_PATH.split(b"/")[3].split(b"-")[0]
    for shared in (False,True):
        src = work/("alias" if shared else "private")
        flags = [b"-Wl,-rpath,"+path.STORE_PATH]+([b"-Wl,-soname,"+path.STORE_PATH] if shared else [])
        path.run("cc","-shared","-fPIC","-nostdlib",*flags,"-x","c","-","-o",src,input=b"int A(void){return 31;}")
        ordinary = src.with_suffix(".ordinary")
        path.run(path.COMMAND,"--set-rpath","A","--output",ordinary,src)
        resident,window,unframed = compare("path",src,ordinary)
        for file,count in [(ordinary,int(shared)),(resident,1),(window,1),(unframed,1)]:
            assert file.read_bytes().count(store_hash) == count
            assert path.run(path.COMMAND,"--print-rpath",file).stdout == b"A\n"
            call = subprocess.run([sys.executable,"-c","import sys,ctypes; print(ctypes.CDLL(sys.argv[1]).A())",file],
                                  capture_output=True,env=path.ENV)
            if file == unframed:
                assert call.returncode and b"undefined symbol: A" in call.stderr
            else:
                assert call.returncode == 0 and call.stdout == b"31\n"
        assert resident.read_bytes() == window.read_bytes()
        assert (ordinary.read_bytes() == resident.read_bytes()) == shared
    src = version.build(work)
    ordinary = work/"renamed.so"
    path.run(path.COMMAND,"--replace-needed",version.OLD,version.NEW,"--output",ordinary,src)
    resident,window,unframed = compare("version",src,ordinary)
    assert ordinary.read_bytes() == resident.read_bytes() == window.read_bytes()
    for file,expected in [(src,"31"),(ordinary,"79")]:
        seen = version.inspect(file)
        assert seen["normal"]["value"] == expected and seen["preload_old"]["value"] == "31"
    assert b"answer@PACKAGE_1" not in path.run("readelf","--dyn-syms","-W",unframed).stdout


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-occurrence-policy.") as directory:
        run(Path(directory))
