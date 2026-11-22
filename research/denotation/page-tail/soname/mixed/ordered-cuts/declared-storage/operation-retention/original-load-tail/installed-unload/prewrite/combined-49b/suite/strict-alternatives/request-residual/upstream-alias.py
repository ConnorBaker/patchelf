"""Distinguish equal strings from references to the same terminator in upstream SET."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
UPSTREAM = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"


def names(path):
    data = subprocess.check_output(["readelf", "-dW", path], text=True)
    return re.findall(r"\((SONAME|RUNPATH|RPATH)\).*?\[([^\]]*)\]", data)


def run(editor, tmp):
    assert hashlib.sha256(editor.read_bytes()).hexdigest() == UPSTREAM
    seed = gzip.decompress((HERE.parents[1]/"60-cli-path-occurrences.elf.gz").read_bytes())
    base = bytearray(seed)
    assert base[753:768] == b"__gmon_start__\0"
    # Use one identical unused weak spelling in both inputs to supply a second NUL.
    base[753:767] = b"/selected-long"
    assert int.from_bytes(base[65008:65016],"little") == 14
    results = {}
    for kind, value in [("distinct", 1), ("shared", 126)]:
        src = tmp/(kind+".so")
        struct.pack_into("<Q", base, 65016, value)
        src.write_bytes(base)
        def command(label, source, *flags):
            out = tmp/(kind+"-"+label+".so")
            subprocess.run([editor,*flags,"--output",out,source],check=True)
            return out
        path = command("short",src,"--set-rpath","/s")
        name = command("name",src,"--set-soname","changed")
        sequential = command("sequential",name,"--set-rpath","/s")
        compound = command("compound",src,"--set-soname","changed","--set-rpath","/s")
        longer = command("long",src,"--set-rpath","/significantly-longer")
        files = {"source":src,"short":path,"sequential":sequential,"compound":compound,"long":longer}
        results[kind] = {key:names(p) for key,p in files.items()}
        results[kind]["sourceSHA"] = hashlib.sha256(src.read_bytes()).hexdigest()
    x,y = results["distinct"],results["shared"]
    assert x["source"] == y["source"] == [("SONAME","/selected-long"),("RUNPATH","/selected-long"),("RPATH","/earlier")]
    assert x["short"][:-1] == y["short"][:-1] == [("SONAME","/selected-long"),("RUNPATH","/s")]
    assert x["short"][-1] == ("RPATH","/earlier") and y["short"][-1] == ("RPATH","/s")
    assert x["sequential"] == y["sequential"] == x["compound"] == y["compound"] == [
        ("SONAME","changed"),("RUNPATH","/s"),("RPATH","/earlier")]
    assert x["long"] == y["long"] and x["long"][-1] == ("RPATH","/significantly-longer")
    return results


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-ordinal-references-") as stage:
        print(json.dumps(run(Path(sys.argv[1]).resolve(),Path(stage)),indent=2))
