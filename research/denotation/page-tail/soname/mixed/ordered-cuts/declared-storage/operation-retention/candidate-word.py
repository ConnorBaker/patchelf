"""Vary the proposed retained word on the real typed ADD command."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
TAIL = runpy.run_path(str(HERE.parent / "tail-only.py"))
SUITE = runpy.run_path(str(HERE.parent / "cases.py"))
TABLE = runpy.run_path(str(HERE.parent / "normal-native-d11194a45/suite/width.py"))["table"]


def run(sdk, prefix, work):
    assert hashlib.sha256((prefix/"Patchelf/CLI/Flags.olean").read_bytes()).hexdigest() == "d39e79e489b455200a4df220cd0b3130f8a8609e7bc5ae0aab8bf8035e9cd6be"
    SUITE["make"](work)
    library = work / "lib/long-directory-name"
    library.parent.mkdir()
    subprocess.run(["cc","-shared","-fPIC","-nostdlib","-Wl,--build-id=none","-x","c","-","-o",library],
                   input="int package_observation=917;",text=True,check=True)
    command = work / "Entry.lean"
    command.write_text("import Patchelf.Main\n")
    env=dict(os.environ, LEAN_PATH=str(prefix))
    tool=[sdk/"lean","--run",command,"--add-needed",TAIL["REQUEST"]]
    source=work/"bin/original"
    source.parent.mkdir()
    output=source.with_name("output")
    results=[]
    for pos, data in [(160,b"\x85"),(160,b"\x81\x12\x23\x34\x45\x56\x67\xf8"),
                      (162,b"\xa7\xb8\xc9"),(167,b"\xff"),(167,b"\xff\xc1"),(168,b"\xc1")]:
        image=bytearray((work/"width96").read_bytes())
        struct.pack_into("<HQQ",image,270,8,0x400198+pos,len(data))
        image[0x198+pos:0x198+pos+len(data)]=data
        source.write_bytes(image)
        source.chmod(0o755)
        output.unlink(missing_ok=True)
        assert TAIL["loaded"](source,len(data))==[data.hex(),"0"] and subprocess.run([source]).returncode==53
        p=subprocess.run(tool+["--output",output,source],capture_output=True,text=True,env=env)
        row={"position":pos,"payload":data.hex(),"input":hashlib.sha256(image).hexdigest(),
             "status":p.returncode,"error":p.stderr.strip()}
        if p.returncode:
            assert not output.exists()
        else:
            output.chmod(0o755)
            info=TABLE(output.read_bytes())
            loaded=TAIL["loaded"](output,len(data))
            provider=subprocess.check_output([sys.executable,"-IS","-c",
                'import ctypes,sys;print(ctypes.c_int.in_dll(ctypes.CDLL(sys.argv[1]),"package_observation").value)',output],text=True).strip()
            row.update(sha=info["sha"],object=loaded[0],sectionSize=info["section"][1],programOffset=info["program"][0],
                       ignoredValue=next((v for t,v in info["programRows"] if t==16),None),
                       startup=subprocess.run([output]).returncode,provider=int(provider))
            assert info["fits"] and info["declared"]==data.hex() and loaded==[data.hex(),"0"]
            assert row["startup"]==53 and provider=="917"
        assert source.read_bytes()==image
        results.append(row)
    return results

if __name__=="__main__":
    sdk, prefix=map(lambda s:Path(s).resolve(),sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="patchelf-add-word-") as tmp:
        print(json.dumps(run(sdk,prefix,Path(tmp)),indent=2))
