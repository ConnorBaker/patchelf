"""Apply a real editor to agreeing source names with two different LOAD origins."""
from pathlib import Path
from tempfile import TemporaryDirectory
from replay import interp, named_interp
import argparse
import hashlib
import json
import struct
import subprocess

def origin(image, address, length):
    base = struct.unpack_from("<Q", image, 32)[0]
    stride, count = struct.unpack_from("<HH", image, 54)
    for index in range(count):
        kind, _, pos, va, _, size, _, _ = struct.unpack_from("<II6Q", image, base + index * stride)
        if kind == 1 and va <= address and address + length <= va + size:
            return pos + address - va
    raise ValueError("no declared LOAD origin")

def observe(image):
    _, pos, va, size = interp(image)
    mapped = origin(image, va, size)
    return (named_interp(image)[1], image[pos:pos+size], image[mapped:mapped+size])

def run(editor):
    here = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="fitting-loader-") as temp:
        root = Path(temp)
        a, b = root/"loader-A", root/"loader-B"
        source, output = root/"original", root/"edited"
        system = Path("/bin/true").read_bytes()
        _, pos, _, size = interp(system)
        loader = Path(system[pos:pos+size-1].decode()).resolve(strict=True)
        c = root/"probe.c"
        c.write_text((here/"lookup.c").read_text() + "\nconst char duplicate[] = " + json.dumps(str(a)) + ";\n")
        subprocess.run(["cc",c,"-o",source,"-ldl","-Wl,--dynamic-linker="+str(a)],check=True)
        data = bytearray(source.read_bytes())
        header, _, _, _ = interp(data)
        symbols = subprocess.check_output(["nm","-n",source],text=True).splitlines()
        duplicate, = [int(line.split()[0],16) for line in symbols if line.split()[-1] == "duplicate"]
        struct.pack_into("<QQ",data,header+16,duplicate,duplicate)
        source.write_bytes(data)
        encode = lambda path: str(path).encode()+b"\0"
        assert observe(data) == (encode(a),)*3
        assert origin(data,duplicate,len(encode(a))) != interp(data)[1]
        a.symlink_to(loader)
        b.symlink_to(loader)
        initial = subprocess.check_output([source,a,b],text=True).splitlines()
        assert initial == ["loaded","absent"] and not b.exists()
        a.unlink()
        output.write_bytes(b"sentinel")
        cmd = subprocess.run([editor,"--set-interpreter",b,"--output",output,source],capture_output=True)
        assert source.read_bytes() == data
        row = dict(editorSHA256=hashlib.sha256(Path(editor).read_bytes()).hexdigest(),status=cmd.returncode,
                   originalRegistered=initial)
        if cmd.returncode:
            assert output.read_bytes() == b"sentinel"
            row["diagnostic"] = cmd.stderr.decode().strip()
        else:
            names = observe(output.read_bytes())
            assert names[:2] == (encode(b),)*2
            row["mappedPath"] = {encode(a):"A",encode(b):"B"}[names[2]]
            b.symlink_to(loader)
            output.chmod(0o755)
            row["registeredAfterEdit"] = subprocess.check_output([output,a,b],text=True).splitlines()
        return row

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor", type=Path)
    print(json.dumps(run(parser.parse_args().editor.resolve(strict=True)),indent=2))
