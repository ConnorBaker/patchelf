"""Observe a real zlib finalizer, including one-bit controls, in fresh processes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REQUEST = "$ORIGIN/../lib/long-directory-name"
SRC = "52a1d5c0cbffb3596c7f0636cb1af8e131e00eb77ff92d1353057d5161d420d3"
UPSTREAM = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
NATIVE = {"selected": "9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981",
          "d111": "301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kwargs).stdout


def physical(data, address, size):
    start, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    found = []
    for i in range(count):
        tag, _, offset, va, _, filesz, _, _ = struct.unpack_from("<IIQQQQQQ", data, start + i*stride)
        if tag == 1 and va <= address and address + size <= va + filesz:
            found.append(offset + address - va)
    assert len(found) == 1
    return found[0]


def source_line(path, empty):
    listing = run(["gdb","-q","-batch","-nx","-nh","-iex","set auto-load off",
                   "-iex","set debuginfod enabled off","-iex","set debug-file-directory "+str(empty),
                   "-ex","file "+str(path),"-ex","info line zlibVersion",
                   "-ex","python print('owned-debug', [o.filename for o in gdb.objfiles() if o.owner])"],
                  env=dict(os.environ,DEBUGINFOD_URLS="",DEBUGINFOD_CACHE_PATH=str(empty)))
    resolved = 'Line 28 of' in listing and 'zutil.c"' in listing and '0xfc80' in listing
    attached = "9160556995b447230c1130e64ae287b1eec3b6.debug" in listing.split("owned-debug ")[-1]
    assert resolved == attached, listing
    return "zutil.c:28" if resolved else None


def collect(tmp, args):
    assert os.uname().machine == "aarch64" and os.sysconf("SC_PAGE_SIZE") == 4096
    assert sha(args.libz) == SRC and sha(args.upstream) == UPSTREAM
    package = tmp / "bin"
    package.mkdir()
    (tmp / "lib").mkdir()
    run(["cc","-shared","-fPIC","-xc","-","-o",tmp/"lib/long-directory-name"],
        input="int package_observation = 917;")
    run(["cc","-Wall","-Wextra","-Werror",HERE/"unload.c","-ldl","-o",tmp/"read"])
    source = package / "original"
    shutil.copyfile(args.libz, source)
    editors = {"upstream":args.upstream}
    for name, digest in NATIVE.items():
        path = tmp / name
        with path.open("wb") as f:
            subprocess.run(["zstd","-qdc",args.archives/digest/"patchelf.zst"],stdout=f,check=True)
        assert sha(path) == digest
        path.chmod(0o700)
        editors[name] = path
    cases = {"original":source}
    for name, editor in editors.items():
        for suffix, request in [("package",REQUEST),("libc","libc.so.6")]:
            path = package / (name+"-"+suffix)
            run([editor,"--add-needed",request,"--output",path,source])
            cases[path.name] = path

    changed = cases["d111-package"].read_bytes()
    at = physical(changed, 0x300a0, 8)
    assert changed[at:at+8] == b"91605569"
    for name, index, bit in [("guard-low-bit",at,1),("guard-other-bit",at,2),("neighbor-low-bit",at+1,1)]:
        data = bytearray(changed)
        data[index] ^= bit
        path = package / name
        path.write_bytes(data)
        cases[name] = path
    path = package / "eight-zero"
    path.write_bytes(changed[:at] + bytes(8) + changed[at+8:])
    cases[path.name] = path
    if args.candidate:
        path = package / "candidate"
        shutil.copyfile(args.candidate, path)
        cases[path.name] = path

    if args.debuginfo:
        assert sha(args.debuginfo) == "f89b86f192fdd48f5d7fc7c852599aa1715f6b79bf78250168b005b163ba59f8"
        shutil.copyfile(args.debuginfo, package/"9160556995b447230c1130e64ae287b1eec3b6.debug")
        (tmp/"empty").mkdir()
    rows = {}
    original = source.read_bytes()
    fini = original[physical(original,0x2190,76):][:76]
    for label, path in cases.items():
        data = path.read_bytes()
        offset = physical(data,0x2190,len(fini))
        assert data[offset:offset+len(fini)] == fini
        relocations = run(["readelf","-rW",path])
        for addr, value in [(0x2fc60,"2190"),(0x30098,"30098")]:
            assert re.search(rf"^{addr:016x}\s+\S+\s+R_AARCH64_RELATIVE\s+{value}$", relocations, re.M)
        dyn = run(["readelf","-dW",path])
        assert re.search(r"\(FINI_ARRAY\)\s+0x2fc60\b", dyn)
        needed = re.findall(r"\(NEEDED\).*?\[(.*?)\]", dyn)
        initial = ["libc.so.6","ld-linux-aarch64.so.1"]
        added = [] if label == "original" else ["libc.so.6" if label.endswith("-libc") else REQUEST]
        assert needed == added + initial, (label,needed)
        version, crc, guard, called = run([tmp/"read",path]).split()
        assert version == "1.3" and crc == "cbf43926"
        assert int(called) == 1-(bytes.fromhex(guard)[0]&1)
        # objcopy needs a distinct output path to keep the observed input immutable.
        snapshot = sha(path)
        section = tmp/"debug-link"
        run(["objcopy","--dump-section",".gnu_debuglink="+str(section),path,tmp/"inspection-copy"])
        assert sha(path) == snapshot
        debug = section.read_bytes()
        end = debug.index(0)
        crc_at = (end+4) // 4 * 4
        debuglink = dict(name=debug[:end].decode("ascii"),crc32=debug[crc_at:crc_at+4][::-1].hex(),
                         extra=len(debug)-crc_at-4,sha=hashlib.sha256(debug).hexdigest())
        rows[label] = dict(sha=sha(path),needed=needed,zlibVersion=version,crc32=crc,guard=guard,
                           callbacksBeforeProcessExit=int(called),debuglink=debuglink)
        if args.debuginfo:
            resolved = source_line(path,tmp/"empty")
            assert bool(resolved) == (debuglink["name"]=="9160556995b447230c1130e64ae287b1eec3b6.debug")
            rows[label]["zlibVersionSourceLine"] = resolved
    assert rows["original"]["callbacksBeforeProcessExit"] == rows["upstream-package"]["callbacksBeforeProcessExit"] == 1
    assert [rows[key]["callbacksBeforeProcessExit"] for key in
            ["d111-package","guard-low-bit","guard-other-bit","neighbor-low-bit","eight-zero"]] == [0,1,0,0,1]
    ref = rows["original"]["debuglink"]
    assert ref["crc32"] == "230bff6a" and ref["extra"] == 0
    assert all(rows[k]["debuglink"] == ref for k in
               ["upstream-package","selected-package","d111-package"] + (["candidate"] if args.candidate else []))
    for label, first in [("guard-low-bit","816"),("guard-other-bit",";16"),("neighbor-low-bit","906")]:
        item = rows[label]["debuglink"]
        assert item["name"] == first+ref["name"][3:] and item["crc32"] == ref["crc32"]
    assert rows["eight-zero"]["debuglink"]["name"] == "" and rows["eight-zero"]["debuglink"]["extra"] == 44
    assert sha(args.libz) == sha(source) == SRC
    return dict(editorDigests=dict(upstream=UPSTREAM,**NATIVE),guardVA=0x300a0,
                changedBacking=at,finalizerCodeSha256=hashlib.sha256(fini).hexdigest(),cases=rows)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ["archives","upstream","libz"]:
        p.add_argument(name,type=Path)
    p.add_argument("--candidate",type=Path)
    p.add_argument("--debuginfo",type=Path,help="official Ubuntu debug object for build ID 299160556995b447230c1130e64ae287b1eec3b6")
    with tempfile.TemporaryDirectory(prefix="libz-unload-") as tmp:
        print(json.dumps(collect(Path(tmp),p.parse_args()),indent=2))
