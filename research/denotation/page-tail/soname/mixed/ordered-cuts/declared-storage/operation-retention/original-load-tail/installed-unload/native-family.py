"""Check installed libz with actual combined native commands in fresh processes."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
probe = runpy.run_path(str(HERE/"replay.py"))
run, sha = probe["run"], probe["sha"]


INITIAL_NATIVE = "0643891ecb5debd27a623f38e3878f3bc18a6464dc101f43df263fa10bea692a"


def family(tmp, candidate, upstream, archives, libz, debug, candidate_sha):
    assert os.uname().machine == "aarch64" and os.sysconf("SC_PAGE_SIZE")==4096
    assert sha(libz)==probe["SRC"] and sha(upstream)==probe["UPSTREAM"]
    assert sha(candidate)==candidate_sha
    assert sha(debug)=="f89b86f192fdd48f5d7fc7c852599aa1715f6b79bf78250168b005b163ba59f8"
    bindir=tmp/"bin"
    bindir.mkdir()
    (tmp/"lib").mkdir()
    (tmp/"empty").mkdir()
    shutil.copyfile(debug,bindir/"9160556995b447230c1130e64ae287b1eec3b6.debug")
    run(["cc","-Wall","-Wextra","-Werror",HERE/"unload.c","-o",tmp/"read","-ldl"])
    run(["cc","-shared","-fPIC","-xc","-","-o",tmp/"lib/long-directory-name"],input="int package_observation=917;")
    selected=tmp/"selected"
    with selected.open("wb") as out:
        subprocess.run(["zstd","-qdc",archives/probe["NATIVE"]["selected"]/"patchelf.zst"],stdout=out,check=True)
    selected.chmod(0o755)
    assert sha(selected)==probe["NATIVE"]["selected"]
    operand=probe["REQUEST"]
    records={}
    for editor,exe in [("candidate",candidate),("selected",selected),("upstream",upstream)]:
        for op,tag,argv in [("add","NEEDED",["--add-needed"]),("runpath","RUNPATH",["--set-rpath"]),
                            ("rpath","RPATH",["--force-rpath","--set-rpath"]),("soname","SONAME",["--set-soname"])]:
            out=bindir/(editor+"-"+op)
            out.write_bytes(b"original destination")
            proc=subprocess.run([exe,*argv,operand,"--output",out,libz],capture_output=True,text=True)
            record=dict(status=proc.returncode,error=proc.stderr.strip(),sha=sha(out))
            if proc.returncode:
                assert out.read_bytes()==b"original destination"
            else:
                dyn=run(["readelf","-dW",out])
                assert re.search(r"\("+tag+r"\)[^\n]*\["+re.escape(operand)+r"\]",dyn)
                version,crc,guard,called=run([tmp/"read",out]).split()
                assert version=="1.3" and crc=="cbf43926" and int(called)==1-(bytes.fromhex(guard)[0]&1)
                record.update(zlibVersion=version,crc32=crc,guard=guard,atUnload=int(called),
                              sourceLine=probe["source_line"](out,tmp/"empty"))
            records[editor+"-"+op]=record
    assert sha(libz)==probe["SRC"]
    return records


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ["candidate","upstream","archives","libz","debug"]:
        parser.add_argument(key,type=lambda x:Path(x).resolve())
    parser.add_argument("--candidate-sha",default=INITIAL_NATIVE)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="root-native-libz-") as t:
        print(json.dumps(family(Path(t),**vars(args)),indent=2))
