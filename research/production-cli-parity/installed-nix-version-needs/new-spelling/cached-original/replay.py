"""Exercise a new fitting Nix search path on inputs with an upstream resolution note."""
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(here))
from client import native

cpp, lean, scanner, out = [Path(a).resolve() for a in sys.argv[1:]]
out.mkdir()
sources = json.loads(gzip.decompress((here.parent / "requests.json.gz").read_bytes()))["sources"]


def notes(data):
    ph = struct.unpack_from("<Q", data, 32)[0]
    size, count = struct.unpack_from("<HH", data, 54)
    found = []
    for i in range(count):
        kind, _, start, _, _, length, _, _ = struct.unpack_from("<II6Q", data, ph + i * size)
        if kind != 4:
            continue
        at, end = start, start + length
        while at + 12 <= end:
            names, desc, ty = struct.unpack_from("<III", data, at)
            name = at + 12
            body = name + (names + 3) // 4 * 4
            after = body + (desc + 3) // 4 * 4
            assert after <= end
            if ty == 0x63a86cb6 and data[name:name + names] == b"NixOS\x00":
                found.append(hashlib.sha256(data[body:body + desc]).hexdigest())
            at = after
    return found


rows = {}
for role, meta in sources.items():
    original, provider = Path(meta["path"]), Path(meta["provider"])
    assert hashlib.sha256(original.read_bytes()).hexdigest() == meta["sha256"]
    store_name = provider.relative_to("/nix/store").parts[0]
    cached = out / (role + "-cached")
    build = subprocess.run([cpp, "--build-resolution-cache", "--output", cached, original],
                           text=True, capture_output=True, check=True)
    cache_notes = notes(cached.read_bytes())
    assert len(cache_notes) == 1
    before = subprocess.check_output([cpp, "--print-rpath", cached], text=True).rstrip("\n")
    parts = before.split(":")
    assert parts.count(str(provider.parent)) == 1
    request = ":".join("$ORIGIN/providers" if x == str(provider.parent) else x for x in parts)
    assert len(request) < len(before)
    def scan(file):
        return store_name in subprocess.check_output([scanner, file, store_name], text=True).splitlines()
    rows[role] = dict(source=meta["sha256"], cached=hashlib.sha256(cached.read_bytes()).hexdigest(),
                      sourceNotes=cache_notes, cacheBuilderStderr=build.stderr, cachedReference=scan(cached),
                      request=request, edits={})
    for name, editor in (("upstream", cpp), ("lean", lean)):
        work = out / (role + "-" + name)
        work.mkdir()
        (work / "providers").mkdir()
        (work / "providers" / provider.name).symlink_to(provider)
        dest = work / original.name
        dest.write_bytes(b"sentinel")
        dest.chmod(0o755)
        edit = subprocess.run([editor, "--set-rpath", request, "--output", dest, cached],
                              capture_output=True, text=True)
        data = dest.read_bytes()
        result = dict(status=edit.returncode, diagnostic=edit.stderr, unchanged=data == b"sentinel")
        if edit.returncode == 0:
            result.update(sha256=hashlib.sha256(data).hexdigest(), notes=notes(data),
                          electedReference=scan(dest), rawOccurrences=data.count(store_name[:32].encode()),
                          exactPath=subprocess.check_output([cpp, "--print-rpath", dest], text=True) == request+"\n",
                          guest=native(dest, role, provider, Path(sources["cli"]["path"])))
        rows[role]["edits"][name] = result
    (out / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
