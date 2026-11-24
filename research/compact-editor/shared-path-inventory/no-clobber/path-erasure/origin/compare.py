"""Compare fixed GNU string-pool coordinates and named vs mapped search on working DSOs."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import hashlib
import json
import struct
import sys

ap = ArgumentParser(description=__doc__)
ap.add_argument("tests", type=Path)
ap.add_argument("reference", type=Path)
ap.add_argument("output", type=Path)
ap.add_argument("editors", nargs="+", metavar="label=path")
args = ap.parse_args()
sys.path.insert(0, str(args.tests.resolve()))
import comparison as c

def sha(b):
    return hashlib.sha256(b).hexdigest()

def decoded(b, i):
    return b[i:b.index(0, i)].decode()

def layout(data):
    _, _, sections = c.sections(data)
    dyn = next(s for s in sections if s[1] == 6)
    st = sections[dyn[6]]
    assert st[1] == 3
    pool, words, _ = c.dynamic(data)
    def values(tag):
        return [decoded(pool, struct.unpack_from("<Q", data, p)[0]) for p in words.get(tag, [])]
    return st, {"needed": values(1), "rpath": values(15), "runpath": values(29)}

def attach_view(source, out, named):
    # GNU objcopy adds an independent metadata section. Give the two sections
    # their public and package labels, leaving the GNU DYNAMIC section link intact.
    shadow = out.with_suffix(".strings")
    shadow.write_bytes(named)
    c.run(["objcopy", "--add-section", f".package_names={shadow}", source, out])
    b = bytearray(out.read_bytes())
    start, step, ss = c.sections(b)
    shstr = ss[struct.unpack_from("<H", b, 62)[0]]
    labels = b[shstr[4]:shstr[4]+shstr[5]]
    by_name = {decoded(labels, s[0]): i for i, s in enumerate(ss)}
    i, j = by_name[".dynstr"], by_name[".package_names"]
    struct.pack_into("<I", b, start+i*step, ss[j][0])
    struct.pack_into("<II", b, start+j*step, ss[i][0], 3)  # SHT_STRTAB
    out.write_bytes(b)

def small(res):
    return {"status":res.returncode, "stdout":res.stdout, "stderr":res.stderr}

def observe(tool, src, case, w, fixture):
    data = src.read_bytes()
    st, linked = layout(data)
    pos, va, size = st[4], st[3], st[5]
    old = data[pos:pos+size]
    out = w/"published"
    out.write_bytes(b"sentinel")
    result = c.run([tool,"--no-clobber-old-sections","--print-rpath",case,"--output",out,src], ok=False)
    row = {"command":small(result), "original_pool":[pos, va, size, sha(old)]}
    actual = out.read_bytes()
    row["output_sha256"] = sha(actual)
    if result.returncode:
        assert actual == b"sentinel"
        return row
    assert actual != b"sentinel"
    now = actual[pos:pos+size]
    row["old_file_pool"] = {"bytes":now.hex(), "unchanged":now == old}
    _, row["linked"] = layout(actual)
    for key, opt in [("named_path","--print-rpath"),("named_needed","--print-needed")]:
        row[key] = c.run([args.reference,opt,out]).stdout.splitlines()
    for label, env in [("process",c.ENV),("explicit_provider",dict(c.ENV, LD_LIBRARY_PATH=str(w/"old")))]:
        probe = c.run([w/"old_range", out, str(va), str(size)], env=env, ok=False)
        row[label] = small(probe)
        if not probe.returncode:
            value, suffix, mapped = probe.stdout.strip().split()
            assert value == "17" and suffix == ("43" if fixture == "shared" else "-1")
            row[label]["old_pool_unchanged"] = mapped == old.hex()
        else:
            assert label == "process" and "libfirst.so" in probe.stderr and case == "--remove-rpath"
    row["original_linked"] = linked
    return row

tools = {"upstream":args.reference.resolve(), **{k:Path(p).resolve() for k,p in (s.split("=",1) for s in args.editors)}}
with TemporaryDirectory(prefix="patchelf-kept-origin-") as tmp:
    w = Path(tmp)
    c.libraries(w)
    c.library(w/"new/libother.so", "int package_value(void){return 83;}", "-Wl,-soname,libother.so")
    c.run(["cc","-Wall","-Werror",Path(__file__).with_name("old_range.c"),"-ldl","-o",w/"old_range"])
    for name, path, extra in [("shared", f"{w}/old:{w}/unused/witness", "int witness(void){return 43;}"),
                              ("one",str(w/"old"), "")]:
        c.library(w/name, "extern int package_value(void); int observe(void){return package_value();}"+extra,
                  "-Wl,-soname,libguest.so", "-Wl,-rpath,"+path, "-Wl,--no-as-needed", "-L"+str(w/"old"), "-lfirst")
    for orig, split in [("original","split-both"),("one","split-one")]:
        pool, _, _ = c.dynamic((w/orig).read_bytes())
        attach_view(w/orig,w/split,pool.replace(b"libfirst.so",b"libother.so"))
    record = {"native_sha256":{k:sha(p.read_bytes()) for k,p in tools.items()}, "package_root":str(w), "sources":{}, "cases":{}}
    for fixture in ("original","shared","split-both","split-one"):
        src = w/fixture
        assert c.run([w/"load", src]).stdout == "17\n"
        record["sources"][fixture] = {"sha256":sha(src.read_bytes()),"named_needed":c.run([args.reference,"--print-needed",src]).stdout.splitlines(),
                                       "linked":layout(src.read_bytes())[1]}
        record["cases"][fixture] = {k:{op:observe(t,src,op,w,fixture) for op in ("--shrink-rpath","--remove-rpath")} for k,t in tools.items()}
    # Record the actual dynsym st_name and DT_RUNPATH indices in their shared pool.
    data = (w/"shared").read_bytes()
    pool, slots, _ = c.dynamic(data)
    start, = struct.unpack_from("<Q", data, slots[29][0])
    sym = next(s for s in c.sections(data)[2] if s[1] == 11)
    indices = [struct.unpack_from("<I", data, i)[0] for i in range(sym[4],sym[4]+sym[5],sym[9])]
    witness, = [idx for idx in indices if decoded(pool, idx) == "witness"]
    assert start < witness and pool.index(0,start) == pool.index(0,witness)
    record["sources"]["shared"]["shared_terminator"] = {"runpath":start,"witness":witness,"nul":pool.index(0,start)}
    for fixture in ("original","shared"):
        for label in ("upstream","candidate","delete_guard"):
            if label not in tools:
                continue
            paths = record["cases"][fixture][label]
            for op, result in paths.items():
                assert result["command"]["status"] == 0 and result["command"]["stdout"] == record["sources"][fixture]["linked"]["runpath"][0]+"\n"
                shrink = op == "--shrink-rpath"
                expected = [str(w/"old")] if shrink else []
                assert result["linked"]["runpath"] == expected and result["named_path"] == (expected or [""])
                assert result["old_file_pool"]["unchanged"] == result["explicit_provider"]["old_pool_unchanged"] == (not shrink or fixture == "shared")
                assert result["process"]["status"] == (0 if shrink else 1)
    for name, path in [("split-one", ""), ("split-both", str(w/"new"))]:
        assert record["sources"][name]["named_needed"] == ["libother.so"]
        assert record["sources"][name]["linked"]["needed"] == ["libfirst.so"]
        outputs = record["cases"][name]
        assert outputs["upstream"]["--shrink-rpath"]["named_path"] == [path]
        for label in ("selected","candidate","delete_guard"):
            if label in outputs:
                assert all(r["command"]["status"] == 1 and "named path owners differ" in r["command"]["stderr"] for r in outputs[label].values())
    if "loosen_owner" in tools:
        assert record["cases"]["split-one"]["loosen_owner"]["--shrink-rpath"]["named_path"] == [str(w/"old")]
    args.output.write_bytes(gzip.compress(json.dumps(record,sort_keys=True,indent=1).encode()+b"\n",mtime=0))
