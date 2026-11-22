"""Use the ignored DT_SYMBOLIC value as storage for an originally exported byte."""
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
paired = runpy.run_path(str(HERE / "symbol-address.py"))
recipe = runpy.run_path(str(HERE / "add-witness/replay.py"))
fields = recipe["layout"]["fields"]
q = recipe["layout"]["q"]


def place(original, witness, preserve):
    # Reuse the same ADD rows, pool and page-separated backing as the matched witnesses.
    image = bytearray(paired["make"](original, witness))
    progs, sections = fields(image)
    (directory, dyn), = (r for r in sections if r[1][1] == 6)
    (program, segment), = (r for r in progs if r[1][0] == 2)
    active = segment[5]
    pos, va = dyn[4], dyn[3]
    rows = list(struct.iter_unpack("<QQ",image[pos:pos+active]))
    assert rows[-1] == (0,0) and rows.count((16,0)) == 1 and rows[0][0] == 1
    rows.remove((16,0))
    rows.insert(-1,(16,original[0x238] if preserve else 0))
    newpos, newva = pos+8, va+8
    assert newpos+9*16+8 == 0x238
    image[newpos:newpos+active] = b"".join(struct.pack("<QQ",*row) for row in rows)
    struct.pack_into("<QQQ",image,directory+16,newva,newpos,active)
    struct.pack_into("<QQQ",image,program+8,newpos,newva,newva)
    q(image,sections[6][1][4],newva)
    q(image,sections[3][1][4]+24+8,0x400238)
    return bytes(image)


def main(archive, upstream, root):
    native = root/"candidate"
    with native.open("wb") as f:
        subprocess.run(["zstd","-qdc",archive],stdout=f,check=True)
    assert recipe["h"](native.read_bytes())==recipe["previous"]["tail"]["NATIVE"]["candidate"]
    assert recipe["h"](upstream.read_bytes())==recipe["previous"]["upstream_sha"]
    native.chmod(0o700)
    recipe["run"](native,upstream,root)
    package=root/"elsewhere"
    (package/"lib/withdrawn").rename(package/"lib/long-directory-name")
    source=(package/"bin/source").read_bytes()
    witness=(package/"bin/witness").read_bytes()
    positive=place(source,witness,True)
    zero=place(source,witness,False)
    assert [i for i,(a,b) in enumerate(zip(positive,zero)) if a!=b]==[0x238]
    results={}
    for label,data in [("retained",positive),("zero",zero)]:
        file=package/"bin"/label
        file.write_bytes(data)
        file.chmod(0o755)
        view=recipe["get"](data)
        obj=recipe["object_at"](file)
        strings=recipe["names"](data,view)
        _, sections=fields(data)
        _, orig=fields(source)
        assert strings==recipe["names"](witness,recipe["get"](witness))
        assert sections[7][1][3:6]==orig[7][1][3:6]
        assert data[orig[7][1][4]:sum(orig[7][1][4:6])]==source[orig[7][1][4]:sum(orig[7][1][4:6])]
        assert view["fits"] and view["symbol"]==[8,152,1] and view["section"]==view["program"]
        assert obj==[("85" if label=="retained" else "00"),"0","917"]
        subprocess.run([native,"validate",file],capture_output=True,check=True)
        assert subprocess.run([file]).returncode==53
        results[label]=dict(sha=view["sha"],objects=obj,startup=53,program=view["program"],
                            rows=view["programRows"],strings=strings,gotPlt=sections[7][1][3:6])
    return results

if __name__=="__main__":
    archive,upstream=map(lambda p:Path(p).resolve(),sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="patchelf-ignored-word-") as tmp:
        print(json.dumps(main(archive,upstream,Path(tmp)),indent=2))
