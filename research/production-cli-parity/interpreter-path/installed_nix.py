"""Run a real installed Nix CLI with two alternate absolute interpreter names."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import errno
import hashlib
import json
import struct
import subprocess

def loader(image):
    assert image[:6] == b"\x7fELF\x02\x01"
    table = struct.unpack_from("<Q", image, 32)[0]
    stride, count = struct.unpack_from("<HH", image, 54)
    rows = [struct.unpack_from("<II6Q",image,table+i*stride) for i in range(count)]
    p, = [r for r in rows if r[0] == 3]
    origins = [r[2]+p[3]-r[3] for r in rows if r[0] == 1 and
               r[3] <= p[3] and p[3]+p[5] <= r[3]+r[5]]
    assert origins == [p[2]]
    window = image[p[2]:p[2]+p[5]]
    assert window[-1] == 0
    return window.split(b"\0",1)[0].decode()

def run(editor, t):
    root = Path(__file__).resolve().parent
    pins = json.loads((root.parent/"installed-nix-version-needs/cache-bearing-original/fixture-inputs/inputs.json").read_text())["cli"]
    package = Path(pins["base"]).read_bytes()
    digest = lambda x: hashlib.sha256(x).hexdigest()
    assert digest(package) == pins["baseSHA256"]
    cached = subprocess.check_output(["git","-C",root,"cat-file","blob",pins["cachedGit"]])
    assert digest(cached) == pins["cachedSHA256"]
    result = dict(editorSHA=digest(editor.read_bytes()), cases=[])
    for label,original in [("installed",package),("cache-bearing",cached)]:
        src = t/result["editorSHA"]/label/"source/nix"
        src.parent.mkdir(parents=True)
        src.write_bytes(original)
        src.chmod(0o755)
        version = subprocess.check_output([src,"--version"],text=True).strip()
        old = loader(original)
        for kind,dirname in [("short","s"),("long","relocated-"+("r"*80))]:
            work = src.parent.parent/kind
            alias = t/dirname/"ld.so"
            alias.parent.mkdir(exist_ok=True)
            assert (len(str(alias)) > len(old)) == (kind == "long")
            alias.symlink_to(old)
            install = work/"one"
            install.mkdir(parents=True)
            dest = install/"nix"
            dest.write_bytes(b"preserve destination")
            dest.chmod(0o755)
            edit = subprocess.run([editor,"--set-interpreter",alias,"--output",dest,src],capture_output=True)
            row = dict(source=label,inputSHA=digest(original),request=kind,operand=str(alias),requestedBytes=len(str(alias)),status=edit.returncode)
            if edit.returncode:
                assert dest.read_bytes()==b"preserve destination"
                row["diagnostic"]=edit.stderr.decode().strip()
                alias.unlink()
            else:
                target=dest.read_bytes()
                assert loader(target)==str(alias)
                assert subprocess.check_output([dest,"--version"],text=True).strip()==version
                moved=work/"two"
                install.rename(moved)
                assert subprocess.check_output([moved/"nix","--version"],text=True).strip()==version
                alias.unlink()
                try:
                    subprocess.run([moved/"nix","--version"],check=True)
                    raise AssertionError("missing selected loader still started")
                except OSError as error:
                    assert error.errno==errno.ENOENT
                row.update(outputSHA=digest(target),version=version,afterMove=True,withLoaderAbsent="ENOENT",outputBytes=len(target))
            assert src.read_bytes()==original
            result["cases"].append(row)
    return result

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editors",nargs="+",type=Path)
    with TemporaryDirectory(prefix="nix-ld-") as temp:
        print(json.dumps([run(e.resolve(strict=True), Path(temp)) for e in parser.parse_args().editors], indent=2))
