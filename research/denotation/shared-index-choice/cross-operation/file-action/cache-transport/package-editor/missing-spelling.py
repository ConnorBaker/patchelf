"""Check a feasible published observation which the stored-index command declines."""
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
BASE=runpy.run_path(str(HERE.parent/"upstream-boundary.py"))
CACHE=BASE["CACHE"]
from native import fixtures, loader, digest
from cases import NEEDED_WORD, PATH_WORD

CHECK="""import Patchelf.CLI.Flags
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "SOURCE RESULT")
  let original ← IO.FS.readBinFile src
  let result ← IO.FS.readBinFile dst
  let pe ← IO.ofExcept ((parse original).mapError (fun _ => "invalid original"))
  let pairs := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let some r ← IO.ofExcept (NeededReplacement.request original pe.elf pairs) | throw (IO.userError "missing request")
  IO.ofExcept (r.check result)
  IO.ofExcept ((validateBytes result).mapError (fun e => reprStr e))
  let ids := [(25,47),(25,50)]
  let old ← IO.ofExcept (packageObjectReads original ids)
  discard <| IO.ofExcept (old.reopen original result ids)
"""

def run(lean):
    repo=Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
    with TemporaryDirectory(prefix="patchelf-spelling-witness-") as tmp:
        root=Path(tmp)
        fixtures(repo,root)
        src=root/"strict"
        original=src.read_bytes()
        _, rows, names=CACHE["sections"](original)
        dynamic=rows[names.index(b".dynamic")]
        linked=rows[dynamic[6]]
        runtime=rows[names.index(b".dynstr")]
        assert dynamic[4]+8==NEEDED_WORD and struct.unpack_from("<Q",original,NEEDED_WORD)[0]==200
        assert BASE["first_needed"](original)==(b"libboth.so",b"libother.so")
        new_rt,new_sh=b"libboth.so:x\0",b"libother.so:x\0"
        positions=[i for i in range(min(runtime[5]-len(new_rt),linked[5]-len(new_sh))+1)
                   if i%256==original[NEEDED_WORD] and original[runtime[4]+i:runtime[4]+i+len(new_rt)]==new_rt
                   and not any(original[linked[4]+i:linked[4]+i+len(new_sh)])]
        assert positions==[456]
        index,=positions
        at=linked[4]+index
        dst=root/"edited"
        dst.write_bytes(b"untouched")
        args=["--replace-needed","libboth.so","libboth.so:x","--replace-needed","libother.so","libother.so:x","--output",dst,src]
        cli=subprocess.run([lean,"--run",HERE.parents[1]/"FileRun.lean","25:47","25:50","--",*args],capture_output=True,text=True)
        assert cli.returncode==1 and dst.read_bytes()==b"untouched"
        out=bytearray(original)
        out[at:at+len(new_sh)]=new_sh
        struct.pack_into("<Q",out,NEEDED_WORD,index)
        dst.write_bytes(out)
        checks=root/"Check.lean"
        checks.write_text(CHECK)
        subprocess.run([lean,"-DwarningAsError=true","--run",checks,src,dst],check=True)
        assert BASE["first_needed"](out)==(new_rt[:-1],new_sh[:-1])
        assert src.read_bytes()==original and len(out)==len(original)
        loader(dst)
        print("source",digest(original),"ordinary refusal",cli.stderr.strip())
        print("feasible index",index,"linked offset",at,"changed bytes",sum(a!=b for a,b in zip(original,out)),"output",digest(out))
        # In a second source the existing RUNPATH reads the very same zero as an empty string.
        # Replaying the proposed placement changes the linked RUNPATH even though both subscribed low bytes still agree.
        old_live,new_live=bytearray(original),bytearray(out)
        for data in (old_live,new_live):
            assert struct.unpack_from("<Q",data,PATH_WORD-8)[0]==29
            struct.pack_into("<Q",data,PATH_WORD,index)
        for file,data in [(src,old_live),(dst,new_live)]:
            file.write_bytes(data)
            loader(file)
        strings=runpy.run_path(str(HERE.parent/"controls.py"))["strings"]
        paths=lambda data: [[v.decode() for t,v in rs if t==29] for rs in strings(data)]
        assert paths(old_live)==[[""],["libboth.so:x"]] and paths(new_live)==[["libother.so:x"],["libboth.so:x"]]
        checked=subprocess.run([lean,"--run",checks,src,dst],capture_output=True,text=True)
        assert checked.returncode==0 and not checked.stdout and not checked.stderr, checked
        print("enrolled request checker on live zero",checked.returncode,"accepted")
        print("linked and runtime RUNPATH",paths(old_live),paths(new_live))



if __name__=="__main__":
    run(sys.argv[1])
