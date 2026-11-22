"""Compare readers of an opaque package record on actual selected FORCE results."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
REQUEST = "$ORIGIN/../lib"
SOURCE_LENGTH = 1103584
HOLE = (983144, 1044528)
MID = 1048719
ENTRY = b"package-offset-observation\n"
SELECTED = "399cf648cddfae5bc766241c4f680c25f5f1d3d39f33af5f621c94f3f891a5b6"
ZSTD = HERE/"../../../../../../moved-versions/after-clean/native-load.py"
WINNER = HERE/"../../restored-support/fixtures.py"
PRODUCT = HERE/"../../declared-validity-validator-reuse/product-7a3a11569"


def run(args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kwargs).stdout.strip()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record():
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w", compression=zipfile.ZIP_STORED) as archive:
        archive.writestr(zipfile.ZipInfo("record.txt", (2026,1,1,0,0,0)), ENTRY)
    return b.getvalue()


def read_zip(file):
    try:
        with zipfile.ZipFile(file) as archive:
            member = archive.getinfo("record.txt")
            assert archive.read(member) == ENTRY
            return dict(payloadSHA256=sha(ENTRY), localHeader=member.header_offset)
    except zipfile.BadZipFile as ex:
        return dict(error=str(ex))


def observe(path, selected, blob):
    start = HOLE[1] - len(blob)
    body = path.read_bytes()
    with path.open("rb") as f:
        f.seek(start)
        fixed = f.read(len(blob))
        f.seek(start - SOURCE_LENGTH, os.SEEK_END)
        relative = f.read(len(blob))
    native = run([sys.executable, ZSTD, "load", path, "None"]).splitlines()[-1].split()
    assert native[:2] == ["10507", "15000"]
    run([selected, "validate", path])
    rpath = run([selected, "--print-rpath", path])
    return dict(sha256=sha(body), size=len(body), rpath=rpath, valid=True,
                opaqueFixed=fixed == blob, opaqueEOFRelative=relative == blob,
                wholeZIPBlobCopies=body.count(blob), localHeaderCopies=body.count(b"PK\x03\x04"),
                entryDataCopies=body.count(ENTRY), fixedSliceZip=read_zip(io.BytesIO(fixed)),
                archive=read_zip(path), eocdFromEOF=len(body)-body.rfind(b"PK\x05\x06")
                if b"PK\x05\x06" in body else None, mid=body[MID], last=body[-1], zstd=native)


def upper_bindings(prefix):
    normal = json.loads(gzip.decompress((PRODUCT/"main.json.gz").read_bytes()))
    transport = json.loads(gzip.decompress((PRODUCT/"proof-transport/bindings.json.gz").read_bytes()))
    records = transport["records"]
    roles = transport["sources"]["structural"]
    checked = set()
    def verify(name):
        if name in checked:
            return
        checked.add(name)
        module = normal["modules"].get(name) or records.get(roles.get(name, "lib")+"/"+name)
        assert module is not None, name
        base = str(prefix/name.replace(".", "/"))
        assert sha(Path(base+".lean").read_bytes()) == module["sourceSHA"], name
        for suffix, digest in module["facets"].items():
            assert sha(Path(base+suffix).read_bytes()) == digest, (name, suffix)
        for imp in module["direct"]:
            verify(imp)
    for root in ["ClassNormal", "ClassDecision"]:
        verify(root)
    return dict(count=len(checked), sdk=normal["sdk"]["version"])


def replay(selected, installed, d, lean, prefix, upstream=None):
    assert sha(selected.read_bytes()) == SELECTED
    sys.dont_write_bytecode = True
    inherited = runpy.run_path(str(WINNER))
    base = inherited["geom"]["with_os"](inherited["geom"]["zero_comment"](installed.read_bytes()),43,1)
    assert len(base) == SOURCE_LENGTH and not any(base[HOLE[0]:HOLE[1]]) and base[MID] == 0
    reference = json.loads((WINNER.parent.parent/"results.json").read_text())["cases"]["43"]["source"]
    assert sha(base) == reference
    blob = record()
    start = HOLE[1]-len(blob)
    assert len(blob) == 145
    rows, quals, prepared = {}, {}, {}
    comparison = None
    checks = upper_bindings(prefix) if prefix else None
    if checks:
        ledger = json.loads(gzip.decompress((PRODUCT/"main.json.gz").read_bytes()))
        assert sha(lean.read_bytes()) == ledger["sdk"]["lean"]
        direct = run([lean,"--deps",HERE/"Observe.lean"],env=dict(os.environ,LEAN_PATH=str(prefix))).splitlines()
        assert {f for f in direct if f.startswith(str(prefix)+"/")} == {
            str(prefix/"ClassDecision.olean"),str(prefix/"ClassNormal.olean")}

    for case in ["mid", "archive", "archive-mid"]:
        b = bytearray(base)
        if "archive" in case:
            b[start:HOLE[1]] = blob
        if "mid" in case:
            b[MID] = 171
        source, output = d/(case+".so"), d/(case+"-edited.so")
        source.write_bytes(b)
        run([selected, "--force-rpath", "--set-rpath", REQUEST,"--output",output,source])
        rows[case+"-source"] = observe(source, selected, blob)
        rows[case+"-edited"] = observe(output, selected, blob)
        assert rows[case+"-edited"]["rpath"] == REQUEST
        if prefix:
            sub = d/case
            sub.mkdir()
            quals[case] = run([lean, "--run", HERE/"Observe.lean", source,output,sub],
                              env=dict(os.environ,LEAN_PATH=str(prefix)))
            assert all(word in quals[case] for word in ["public-bytes=true", "qualifier=success",
                       "restored-changed=true", "restored-winner=true", "winner-valid=true"]), quals
            assert (sub/"generic").read_bytes() == output.read_bytes()
        if case != "archive":
            continue
        if upstream:
            assert sha(upstream.read_bytes()) == "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
            other = d/"upstream.so"
            run([upstream,"--force-rpath","--set-rpath",REQUEST,"--output",other,source])
            comparison = dict(binary=sha(upstream.read_bytes()),out=observe(other,selected,blob))
            assert comparison["out"]["opaqueFixed"] and "error" in comparison["out"]["archive"]
        edited = output.read_bytes()
        eocd = blob.rindex(b"PK\x05\x06")
        size, offset = struct.unpack_from("<II",blob,eocd+12)
        assert size == 56 and size+offset == eocd
        footer = bytearray(blob[eocd:])
        struct.pack_into("<I",footer,16,len(edited)-start)
        # Independently reconstruct the retained raw candidate and the known
        # collision in its previously empty gap. Compare with actual Lean when supplied.
        raw = bytearray(edited)
        raw[start:HOLE[1]] = bytes(len(blob))
        assert not any(raw[HOLE[0]:HOLE[1]])
        if prefix:
            assert raw == (sub/"raw").read_bytes()
        raw[HOLE[0]] = 193
        displaced = bytes(raw) + bytes(b[HOLE[0]:HOLE[1]])
        if prefix:
            assert raw == (sub/"alternative-body").read_bytes()
            assert displaced == (sub/"displaced").read_bytes()
        for name,body in [
            ("displaced",displaced),
            ("displaced-relative",displaced + bytes(SOURCE_LENGTH-HOLE[1])),
            ("copy-whole",edited+blob),
            ("directory-only",edited+blob[offset:eocd]+footer),
            ("stale-directory",edited+blob[offset:]),
            ("footer-only",edited+footer),
        ]:
            alternative = d/(name+".so")
            alternative.write_bytes(body)
            rows[name] = observe(alternative,selected,blob)
            assert rows[name]["rpath"] == REQUEST
        if prefix:
            cases = {"selected":output, **{k:d/(k+".so") for k in ["directory-only","displaced","footer-only"]}}
            replies = run([lean,"--run",HERE/"Prepared.lean",source,*cases.values()],
                          env=dict(os.environ,LEAN_PATH=str(prefix)))
            for (label,path),line in zip(cases.items(),replies.splitlines(),strict=True):
                filename, publication, mapped = line.split("\t")
                assert filename == str(path) and publication == mapped == "same"
                prepared[label] = dict(publication=publication,mapped=mapped)
        for extra in [0,1]:
            # In CPython the final candidate starts at EOF-(65536+22).
            trial = bytes(b) + bytes(65558 - (len(b)-start-eocd) + extra)
            found = read_zip(io.BytesIO(trial))
            assert ("localHeader" in found) == (extra == 0)
    assert rows["mid-edited"]["mid"] == 171 and rows["archive-mid-edited"]["mid"] == 0
    assert rows["archive-mid-edited"]["last"] == 171
    assert rows["archive-edited"]["opaqueFixed"] and "error" in rows["archive-edited"]["archive"]
    assert not rows["displaced"]["opaqueFixed"] and rows["displaced"]["archive"]["localHeader"] == 1192223
    assert rows["displaced-relative"]["opaqueEOFRelative"]
    assert rows["directory-only"]["archive"]["localHeader"] == start and rows["directory-only"]["entryDataCopies"] == 1
    assert rows["stale-directory"]["archive"].get("error") == "Bad magic number for file header"
    assert rows["copy-whole"]["entryDataCopies"] == 2 and "error" in rows["footer-only"]["archive"]
    return dict(selected=SELECTED,installed=sha(installed.read_bytes()),base=sha(base),python=sys.version.split()[0],
                zipfileSourceSHA256=sha(Path(zipfile.__file__).read_bytes()),recordSHA256=sha(ENTRY),
                bound=checks,qualifiers=quals, prepared=prepared, cases=rows, upstream=comparison)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--selected", required=True,type=Path)
    p.add_argument("--installed", type=Path, default=Path.home()/".mamba/envs/handheld/lib/libzstd.so.1.5.7")
    p.add_argument("--upstream",type=Path)
    p.add_argument("--lean",type=Path)
    p.add_argument("--prefix",type=Path,help="flat selected 7a production and struct/ proof-transport prefix")
    args = p.parse_args()
    assert bool(args.lean) == bool(args.prefix)
    with tempfile.TemporaryDirectory(prefix="elf-zip-observation-") as temp:
        print(json.dumps(replay(args.selected.resolve(),args.installed,Path(temp),args.lean,args.prefix,args.upstream),indent=2))
