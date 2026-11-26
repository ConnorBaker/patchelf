"""Exercise the selected ELF printer and the actual inverse's forward interpretation on four linked DSOs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import platform
import shutil
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[4]
THEORY = ROOT / "theory"
COMMAND = THEORY / ".lake/build/bin/patchelf-theory"
PROBE = """import ElfTheory.Addition
open ElfTheory Editor.Header
def main : List String → IO UInt32
  | [path,arg,w,p,n] => do
    let src ← IO.FS.readBinFile path
    let (i,w,p,n) := (arg.toNat!,w.toNat!,p.toNat!,n.toNat!)
    let cell := fun j : Nat => src[j]?.getD 0
    let fmt := format src
    let text := fun (s : Option ByteArray) => (s.bind String.fromUTF8?).getD "<none>"
    IO.println s!"{(fmt.read src i w).toOption.get!} {Word.valueAt cell i w} {text (Spelling.readAt i w p n cell)}"
    match (Removal.roots src.size).run.run src with
    | .error reason => IO.println reason
    | .ok _ => IO.println "admitted"
    return 0
  | _ => return 2
"""


def run(*args, **kwargs):
    return subprocess.run(args, capture_output=True, check=True, text=True, **kwargs).stdout


def exercise(tmp):
    prefix = "" if platform.machine() in ("aarch64","arm64") else "aarch64-linux-gnu-"
    assembler, linker = [shutil.which(prefix+c) for c in ["as","ld"]]
    probe, obj, lib, target = [tmp/n for n in ["Probe.lean","body.o","dep.so","target.so"]]
    probe.write_text(PROBE)
    results = []
    for abi,suffix in [("ilp32","32"),("lp64","")]:
        for big in [False,True]:
            width,order = (4 if abi == "ilp32" else 8), (">" if big else "<")
            run(assembler,"-mabi="+abi,"-EB" if big else "-EL","-o",obj,"-",input=".text\n.global exported\nexported: ret\n")
            flags = [linker,"-m","aarch64linux"+suffix+("b" if big else ""),"-shared"]
            run(*flags,"-soname","libdep.so","-o",lib,obj)
            run(*flags,"-soname","target.so","-rpath","/read/test","--enable-new-dtags","--no-as-needed",lib,obj,"-o",target)
            data = target.read_bytes()
            number = lambda off, n: int.from_bytes(data[off:off+n],"big" if big else "little")
            soff = number(40 if width == 8 else 32,width)
            stride, count, nameidx = struct.unpack_from(order+"HHH",data,58 if width == 8 else 46)
            sections = [struct.unpack_from(order+("IIQQQQIIQQ" if width == 8 else "10I"),data,soff+j*stride) for j in range(count)]
            start = sections[nameidx][4]
            sec = {data[start+s[0]:data.index(0,start+s[0])].decode():s for s in sections}
            pool,size = sec[".dynstr"][4:6]
            dyn,extent = sec[".dynamic"][4:6]
            assert run(COMMAND,"--print-rpath","--print-needed",target) == "/read/test\nlibdep.so\n"
            readings = []
            for word in range(dyn,dyn+extent,2*width):
                tag = number(word,width)
                if tag == 0:
                    break
                if tag in (1,29):
                    slot = word+width
                    expected = {1:"libdep.so",29:"/read/test"}[tag]
                    index = number(slot,width)
                    assert data[pool+index:pool+index+len(expected)+1] == expected.encode()+b"\0"
                    observed, admission = run("lake","env","lean","--run",probe,target,*map(str,[slot,width,pool,size]),cwd=THEORY).splitlines()
                    public,raw,spelling = observed.split()
                    assert admission == ("admitted" if width == 8 and not big else "requires ELF64 little endian")
                    assert int(public) == index
                    assert spelling == ("<none>" if big else expected)
                    readings.append([tag,slot,index,int(raw),spelling])
            assert {row[0] for row in readings} == {1,29}
            edit = subprocess.run([COMMAND,"--set-rpath","/q","--output",tmp/"edited",target],capture_output=True)
            assert edit.returncode == (0 if (width == 8 and not big) else 1), edit.stderr
            results.append(dict(width=width,endianness="big" if big else "little",pool=[pool,size],rows=readings,set_status=edit.returncode,root_admission=admission))
    return results


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-four-inverses-") as folder:
        print(json.dumps(exercise(Path(folder)),indent=2))
