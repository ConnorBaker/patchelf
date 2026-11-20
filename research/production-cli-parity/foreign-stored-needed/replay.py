"""Replay public replacement, independent GNU readback and explicit guest provider worlds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


p = argparse.ArgumentParser(description=__doc__)
for key in ("candidate", "parent", "oracle", "suite", "ppc", "repository", "native"):
    p.add_argument("--" + key, type=Path, required=True)
args = p.parse_args()
candidate, parent, oracle, suite, ppc, repo, native = (
    path.resolve() for path in vars(args).values()
)
env = {k: v for k, v in os.environ.items()
       if k not in ("LD_LIBRARY_PATH", "LD_PRELOAD", "QEMU_SET_ENV", "QEMU_LD_PREFIX")}
report = {"executables": {k: sha(x.read_bytes()) for k, x in
                         (("candidate", candidate), ("parent", parent), ("oracle", oracle))},
          "fixtures": {}, "results": {}}


def run(cmd, cwd, status=None):
    result = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, timeout=15)
    if status is not None:
        assert result.returncode == status, (cmd, result.returncode, status, result.stderr)
    return result


def flags(exe, src, out, opts, expected, wd):
    out.write_bytes(b"output sentinel")
    original = sha(src.read_bytes())
    r = run([exe, *opts, "--output", out, src], wd, expected)
    assert sha(src.read_bytes()) == original
    if r.returncode:
        assert out.read_bytes() == b"output sentinel", (src, opts)
    return r


def needed(file, wd):
    return run([oracle, "--print-needed", file], wd, 0).stdout.splitlines()


def version(file, wd):
    return run(["readelf", "--version-info", "--wide", file], wd, 0).stdout


def record(name, details):
    report["results"][name] = details


with tempfile.TemporaryDirectory(prefix="foreign-needed-") as tmp:
    wd = Path(tmp)
    ppc_source = wd / "entry"
    tracked = (repo / "tests/endianness/ppc64/main").read_bytes()
    source = bytearray(tracked)
    old_path = run([oracle, "--print-rpath", repo / "tests/endianness/ppc64/main"], wd, 0).stdout.rstrip(b"\n")
    assert old_path and source.count(old_path) == 1
    source[source.index(old_path)] = 255
    assert source[0x380:0x390].hex() == "4e800020000000000000000000000000"
    source[0x380:0x390] = bytes.fromhex("380000013860002a4400000200000000")
    ppc_source.write_bytes(source)
    ppc_source.chmod(0o755)
    report["fixtures"]["tracked_ppc64"] = sha(tracked)
    for arch, trip, emulator, loader in [
        ("ppc", None, "ppc64", "ld-musl-powerpc64.so.1"),
        ("i386", "i686-linux-gnu", "i386", "ld-linux.so.2"),
        ("mips", "mipsel-linux-gnu", "mipsel", "ld.so.1"),
    ]:
        world = wd / arch
        world.mkdir()
        if trip is None:
            source, old, new, success = ppc_source, b"libtest.so", b"test.so", 42
            provider = repo / "tests/endianness/ppc64/libtest.so"
            qemu, ld = ppc / "usr/bin/qemu-ppc64-static", ppc / "adelie/lib" / loader
            paths = str(world)
        else:
            cross = suite / ("cross-" + arch)
            libs = cross / "prefix/usr" / trip / "lib"
            qemu, ld = suite / "usr/bin" / ("qemu-" + emulator + "-static"), libs / loader
            tests = cross / "automake/tests"
            source, old, new, success = tests / "main", b"libfoo.so", b"foo.so", 46
            provider = tests / "libfoo.so"
            shutil.copyfile(tests / "libbar.so", world / "libbar.so")
            paths = str(world) + ":" + str(libs)
        report["fixtures"][arch] = {key: sha(value.read_bytes()) for key, value in
                                     (("source", source), ("provider", provider), ("qemu", qemu), ("loader", ld))}
        opts = ["--print-needed", "--replace-needed", old, new]
        before = needed(source, wd)
        expected = [new if name == old else name for name in before]
        assert old in before
        out = wd / (arch + "-candidate")
        old_error = flags(parent, source, wd / "parent", opts, 1, wd)
        for tool, target in [(oracle, wd / (arch + "-oracle")), (candidate, out)]:
            edit = flags(tool, source, target, opts, 0, wd)
            assert edit.stdout.splitlines() == before and needed(target, wd) == expected
            assert run(["readelf", "--dynamic", "--wide", target], wd, 0).stdout.count(b"[" + new + b"]") == 1
            target.chmod(0o755)
        edits = [i for i,(a,b) in enumerate(zip(source.read_bytes(),out.read_bytes())) if a != b]
        assert len(edits) == 1 and len(source.read_bytes()) == len(out.read_bytes())
        def guest(file, expected_code):
            return run([qemu, ld, "--library-path", paths, file], wd, expected_code)
        # Original and edited programs must select opposite provider filenames.
        for file in (source,out):
            guest(file,127)
        shutil.copyfile(provider, world / os.fsdecode(old))
        guest(source,success)
        guest(out,127)
        (world / os.fsdecode(old)).rename(world / os.fsdecode(new))
        guest(source,127)
        actual = guest(out,success)
        guest(wd / (arch + "-oracle"),success)
        list_out = run([qemu, ld, "--library-path",paths,"--list",out],wd,0)
        assert os.fsencode(world / os.fsdecode(new)) in list_out.stdout
        record(arch, {"needed": [x.hex() for x in expected], "candidate": sha(out.read_bytes()),
                      "oracle": sha((wd/(arch+"-oracle")).read_bytes()), "changed_indices": edits,
                      "producer_parent_error": os.fsdecode(old_error.stderr).strip(),
                      "before_after_by_provider": {"absent":[127,127],"old":[success,127],"new":[127,success]},
                      "guest_stdout": actual.stdout.decode()})
    for label, source in [
        ("i386_verneed", suite / "cross-i386/automake/tests/large-page"),
        ("mipsbe_verneed", repo / "tests/no-rpath-prebuild/no-rpath-mips"),
        ("native_verneed", native),
    ]:
        old,new = b"libc.so.6",b"c.so.6"
        ver_before = version(source,wd)
        assert b"File: "+old in ver_before
        opts = ["--replace-needed",old,new]
        out = wd / label
        flags(candidate,source,out,opts,0,wd)
        expected = [new if x == old else x for x in needed(source,wd)]
        assert needed(out,wd) == expected
        ver_after = version(out,wd)
        assert ver_after == ver_before.replace(b"File: "+old,b"File: "+new)
        used = [(oracle, "oracle")]
        if label == "native_verneed":
            used.append((parent, "parent"))
        checks = {}
        for tool, role in used:
            dest = wd/(label+role)
            flags(tool,source,dest,opts,0,wd)
            assert needed(dest,wd) == expected and b"File: "+new in version(dest,wd)
            checks[role] = sha(dest.read_bytes())
        if label == "native_verneed":
            assert checks["parent"] == sha(out.read_bytes())
        if label == "i386_verneed":
            libs = suite/"cross-i386/prefix/usr/i686-linux-gnu/lib"
            renamed = wd/"renamed-libc"
            renamed.mkdir()
            shutil.copyfile(libs/"libc.so.6",renamed/"c.so.6")
            out.chmod(0o755)
            result = run([suite/"usr/bin/qemu-i386-static",libs/"ld-linux.so.2",
                          "--library-path",renamed,out],wd,0)
            assert result.stdout == b"Hello World\n"
            checks["guest"] = result.stdout.decode()
        record(label, {"encoding":list(source.read_bytes()[4:6]),"source":sha(source.read_bytes()),
                       "candidate":sha(out.read_bytes()), **checks})
    for role, tool in [("candidate",candidate),("oracle",oracle)]:
        combined = wd / ("combined-"+role)
        flags(tool,ppc_source,combined,
              ["--add-rpath","tail","--replace-needed","libtest.so","test.so"],0,wd)
        text = run([oracle,"--print-rpath",combined],wd,0).stdout
        assert text == b"\xff"+old_path[1:]+b":tail\n" and needed(combined,wd) == [b"test.so"]
        tail = wd/"tail"
        tail.mkdir(exist_ok=True)
        shutil.copyfile(repo/"tests/endianness/ppc64/libtest.so",tail/"test.so")
        combined.chmod(0o755)
        guest = run([ppc/"usr/bin/qemu-ppc64-static",ppc/"adelie/lib/ld-musl-powerpc64.so.1",combined],wd,42)
        record("compound_"+role, {"file":sha(combined.read_bytes()),"needed":["test.so"],"runpath":text.hex(),"exit":guest.returncode})
    # Distinct invalid UTF-8 bytes in a new name already present as the old name's suffix.
    assert bytes(ppc_source.read_bytes()).count(b"libtest.so\0") == 1
    raw = wd / "raw"
    raw.write_bytes(ppc_source.read_bytes().replace(b"libtest.so\0",b"\xfeib\xffest.so\0"))
    out = wd / "raw-out"
    flags(candidate,raw,out,["--replace-needed",b"\xffib\xffest.so",b"ignored"],0,wd)
    assert out.read_bytes() == raw.read_bytes()
    flags(candidate,raw,out,["--replace-needed",b"\xfeib\xffest.so",b"\xffest.so"],0,wd)
    assert needed(out,wd) == [b"\xffest.so"]
    record("raw_ppc", {"name":needed(out,wd)[0].hex(),"candidate":sha(out.read_bytes())})
    for label, opts in [
        ("no_stored_name", ["--replace-needed","libtest.so","brand-new-provider.so"]),
        ("path_then_no_store", ["--add-rpath","tail","--replace-needed","libtest.so","brand-new-provider.so"]),
        ("unsupported_mixed", ["--set-execstack","--replace-needed","libtest.so","test.so"]),
    ]:
        out = wd / label
        result = flags(candidate,ppc_source,out,opts,1,wd)
        record(label,{"source_unchanged": True,"sentinel_unchanged":True,"error":os.fsdecode(result.stderr).strip()})
    allocated = wd/"allocated-oracle"
    flags(oracle,ppc_source,allocated,["--replace-needed","libtest.so","brand-new-provider.so"],0,wd)
    assert needed(allocated,wd) == [b"brand-new-provider.so"]
    record("oracle_allocates",{"needed":["brand-new-provider.so"],"file":sha(allocated.read_bytes())})
    # Exercise the conservative named-cache guard without inventing cache contents.
    # Replace a nonessential section's name with the recognized cache name in a fresh shstrtab.
    body = bytearray(ppc_source.read_bytes())
    def number(at,width):
        return int.from_bytes(body[at:at+width],"big")
    def store(at,width,value):
        body[at:at+width] = value.to_bytes(width,"big")
    base,stride,count,names = number(40,8),number(58,2),number(60,2),number(62,2)
    ns = base+stride*names
    nspos,nssize = number(ns+24,8),number(ns+32,8)
    table = body[nspos:nspos+nssize]
    note = b".note.nixos.ldcache\0"
    assert note not in table
    rows = [base+stride*i for i in range(count)]
    row = next(row for row in rows if table[number(row,4):].startswith(b".comment\0"))
    store(row,4,len(table))
    store(ns+24,8,len(body))
    store(ns+32,8,len(table)+len(note))
    body.extend(table+note)
    named_cache = wd/"named-cache"
    named_cache.write_bytes(body)
    assert b".note.nixos.ldcache" in run(["readelf","-SW",named_cache],wd,0).stdout
    refused = flags(candidate,named_cache,wd/"sentinel",["--replace-needed","libtest.so","test.so"],1,wd)
    assert b"cached foreign replacement requires cache policy" in refused.stderr
    record("named_cache_guard",{"fixture":sha(body),"source_unchanged":True,"sentinel_unchanged":True,
                                "error":os.fsdecode(refused.stderr).strip()})
    # Malformed native inputs reach the existing normal parser before stored construction.
    for label,data in [("short",native.read_bytes()[:48]),("bad_elf",b"BAD!"+native.read_bytes()[4:])]:
        src = wd / label
        src.write_bytes(data)
        diagnostics = [flags(exe,src,wd/"sentinel",["--replace-needed","a","b"],1,wd).stderr
                       for exe in (parent,candidate)]
        assert diagnostics[0] == diagnostics[1]
        record("native_"+label, {"parent_candidate_error":os.fsdecode(diagnostics[0]).strip()})
print(json.dumps(report,indent=2))
