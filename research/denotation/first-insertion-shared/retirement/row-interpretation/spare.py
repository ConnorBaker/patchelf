"""Separate the two row-capacity observations on one running GNU-linked DSO."""
import ctypes
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory


def inspect(dso):
    raw = dso.read_bytes()
    endian = "<" if raw[5] == 1 else ">"
    assert raw[:5] == b"\x7fELF\x02"
    shoff = struct.unpack_from(endian+"Q", raw, 40)[0]
    entsize, count = struct.unpack_from(endian+"HH", raw, 58)
    entries = [shoff + i*entsize for i in range(count)]
    [owner] = [at for at in entries if struct.unpack_from(endian+"I", raw, at+4)[0] == 6]
    pos, size = struct.unpack_from(endian+"QQ", raw, owner+24)
    table = list(struct.iter_unpack(endian+"QQ", raw[pos:pos+size]))
    stop = next(i for i,(tag,_) in enumerate(table) if tag == 0)
    assert ctypes.CDLL(str(dso)).resident() == 17
    return {"size":size, "spare":len(table)-stop-1, "tags":[(t,v) for t,v in table[:stop]
            if t in (14, 21, 0x6ffffffb)], "sha256":hashlib.sha256(raw).hexdigest()}


def main():
    selected, candidate = map(lambda s: Path(s).resolve(strict=True), sys.argv[1:])
    records = {}
    with TemporaryDirectory(prefix="patchelf-spare-rows-") as tmp:
        work = Path(tmp)
        for n in [0,1,4]:
            original = work/f"spare-{n}.so"
            subprocess.run(["cc", "-shared", "-nostdlib", "-fPIC", "-fuse-ld=bfd",
                            "-Wl,--hash-style=both", f"-Wl,--spare-dynamic-tags={n}",
                            "-x", "c", "-", "-o", original], input=b"int resident(void){return 17;}\n", check=True)
            start = inspect(original)
            assert start["spare"] == n and start["tags"] == []
            records[str(n)] = {"original":start}
            for label, op in [("flags",["--no-default-lib"]),("debug",["--add-debug-tag"]),
                              ("name",["--set-soname","resident"])]:
                for keep in [False,True]:
                    name = label + ("-keep" if keep else "")
                    outputs = []
                    for i, editor in enumerate([selected, candidate]):
                        out = work/f"{n}-{name}-{i}.so"
                        result = subprocess.run([editor, *(["--no-clobber-old-sections"] if keep else []),
                            *op, "--output", out, original], capture_output=True)
                        outputs.append(inspect(out) if result.returncode == 0 else {
                            "exit":result.returncode, "stderr":result.stderr.decode()})
                    assert outputs[0] == outputs[1], (n, name, outputs)
                    records[str(n)][name] = outputs[0]
            results = records[str(n)]
            for k in ["flags-keep","debug-keep"]:
                assert results[k]["size"] == start["size"]+16 and results[k]["spare"] == n
            assert results["name-keep"]["size"] == start["size"]+(16 if n==0 else 0)
            assert results["name-keep"]["spare"] == max(0,n-1)
    print(json.dumps(records,indent=2))


if __name__ == "__main__":
    main()
