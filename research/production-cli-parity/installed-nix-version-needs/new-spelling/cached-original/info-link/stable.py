"""Compare a layout that keeps both table sizes on the dedicated-note input."""
import gzip
import json
import struct
import subprocess
import sys
from pathlib import Path
from compare import field, fixture, sections, sha

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent.parent))
from client import native


def programs(data):
    start, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    wire = struct.Struct("<II6Q")
    assert size == wire.size
    return [(start + i * size, wire.unpack_from(data, start + i * size)) for i in range(count)]


def deactivate(source):
    data = bytearray(source)
    start, size, rows, names = sections(data)
    i, = [i for i, name in enumerate(names) if name == ".note.nixos.ldcache"]
    row = rows[i]
    assert row[1] == 7
    span = (row[4], row[5])
    offset, = [at for at, ph in programs(data) if ph[0] == 4 and (ph[2], ph[5]) == span]
    name_size, desc_size, kind = struct.unpack_from("<III", data, span[0])
    assert data[span[0]+12:span[0]+12+name_size] == b"NixOS\0" and kind == 0x63a86cb6
    assert 12 + ((name_size + 3) & ~3) + ((desc_size + 3) & ~3) == span[1]
    data[offset:offset+56] = bytes(56)
    data[start+i*size:start+(i+1)*size] = bytes(size)
    data[row[4]:row[4]+row[5]] = bytes(row[5])
    return data


def observe(data):
    _, _, rows, names = sections(data)
    active = []
    for i, (_, ph) in enumerate(programs(data)):
        if ph[0] != 4:
            continue
        at, end = ph[2], ph[2] + ph[5]
        while at + 12 <= end:
            namesz, descsz, kind = struct.unpack_from("<III", data, at)
            name = data[at+12:at+12+namesz]
            at += 12 + ((namesz + 3) & ~3) + ((descsz + 3) & ~3)
            assert at <= end
            if kind == 0x63a86cb6 and name == b"NixOS\0":
                active.append(i)
    return dict(edge=field(data), sections=len(rows), programs=len(programs(data)),
                activeCacheNoteSegments=active, cacheSections=names.count(".note.nixos.ldcache"), sha=sha(data))


cached, candidate, upstream, scanner, work = map(Path, sys.argv[1:])
work.mkdir()
request = json.loads((cached/"results.json").read_bytes())["lib"]["request"]
sources = json.loads(gzip.decompress((here.parents[2]/"requests.json.gz").read_bytes()))["sources"]
provider = Path(sources["lib"]["provider"])
store = provider.relative_to("/nix/store").parts[0]
src = fixture((cached/"lib-cached").read_bytes(), 64)
middle = work / "stable.so"
middle.write_bytes(deactivate(src))
result = dict(original=observe(src), intermediate=observe(middle.read_bytes()), editors={})
for name, editor in (("candidate",candidate),("upstream",upstream)):
    root = work / name
    (root / "providers").mkdir(parents=True)
    (root / "providers" / provider.name).symlink_to(provider)
    dest = root / Path(sources["lib"]["path"]).name
    subprocess.run([editor,"--set-rpath",request,"--output",dest,middle],check=True,capture_output=True)
    scanned = subprocess.check_output([scanner,dest,store],text=True).splitlines()
    row = dict(emitted=observe(dest.read_bytes()), obsolete=store in scanned,
               path=subprocess.check_output([upstream,"--print-rpath",dest],text=True).rstrip("\n")==request,
               guest=native(dest,"lib",provider,Path(sources["cli"]["path"])))
    rebuilt = root / "rebuilt.so"
    p = subprocess.run([editor,"--build-resolution-cache","--output",rebuilt,dest],capture_output=True,text=True)
    row["rebuild"] = dict(status=p.returncode,diagnostic=p.stderr)
    if p.returncode == 0:
        row["rebuild"]["emitted"] = observe(rebuilt.read_bytes())
    result["editors"][name] = row
print(json.dumps(result,indent=2))
