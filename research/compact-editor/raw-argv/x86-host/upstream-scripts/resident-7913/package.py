"""Exercise genuine installed Nix x86-64 packages in a new temporary prefix."""
import gzip
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

NIX = Path("/nix/store")
BOOT = NIX / "zvxyqygyq8wacqgyy2qa7pn19n5iz3pn-patchelf-0.19.2/bin/patchelf"
XZ = NIX / "nflpm51il93hxh2rba6dvz59kaff0i7v-xz-5.8.4-bin/bin/xz"
LIB = NIX / "3xaspbv6nwvihmc3ybmlv0wjjksvpamq-xz-5.8.4/lib/liblzma.so.5"
Q = NIX / "0pdc1hrqm1hiyw25cxjas2mx10sinry8-qemu-for-vm-tests-11.1.2/bin/qemu-x86_64"
STRIP = NIX / "9g7iaik7wkjwlaiyl7ls61pf6q9f98sf-binutils-2.46/bin/strip"
LEAN = "ae6211e8284d19e81bcae6da2c3ed45bfc964352"
CPP = "2b4b49d36b62690860414dd127f567be4f1f3208"
NATIVE = "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(f):
    return digest(f.read_bytes())


def run(*args, check=True, data=None):
    return subprocess.run(args, check=check, input=data, capture_output=True)


def source(f):
    pkg = NIX / f.relative_to(NIX).parts[0]
    def query(flag):
        return run("nix-store", "-q", flag, pkg).stdout.decode().strip()
    return dict(path=str(f), sha256=sha(f), nar=query("--hash"), deriver=query("--deriver"))


def layout(f):
    b = f.read_bytes()
    assert b[:6] == b"\x7fELF\x02\x01"
    off, = struct.unpack_from("<Q", b, 32)
    stride, count = struct.unpack_from("<HH", b, 54)
    rows = []
    for i in range(count):
        kind, flags, pos, va, _, size, mem, align = struct.unpack_from("<IIQQQQQQ", b, off+i*stride)
        if kind in (1,6):
            rows.append(dict(kind=kind, flags=flags, pos=pos, va=va, filesz=size, memsz=mem, align=align))
    return dict(sha256=digest(b), phoff=off, phnum=count, phentsize=stride, loads_and_phdr=rows)


def pad(base, n):
    assert len(base) <= n
    return base+(":/unused"*n)[:n-len(base)]


def rpath(tool, f):
    return run(tool,"--print-rpath",f).stdout.decode().rstrip("\n")


def query_boot(f):
    names = run(Q, f, "--print-needed", f).stdout.decode().splitlines()
    assert names == ["libstdc++.so.6","libm.so.6","libgcc_s.so.1","libc.so.6"]
    return names


def xz_work(work, writers, libc, page, width):
    """Apply each writer (host or actual x86 guest) and move, read and withdraw the provider."""
    stage, moved = work/"stage", work/"moved"
    exe = stage/"bin/xz"
    lib = stage/"lib/liblzma.so.5"
    exe.parent.mkdir(parents=True)
    lib.parent.mkdir()
    shutil.copyfile(XZ, exe)
    exe.chmod(0o755)
    shutil.copyfile(LIB, lib)
    base = "$ORIGIN/../lib:"+libc
    payload = b"x86-64 Nix relocation and GNU strip\n"*100
    def roundtrip(f):
        compressed = run(Q,f,"-zc", data=payload).stdout
        assert run(Q,f,"-dc",data=compressed).stdout == payload
        return digest(compressed)
    before = roundtrip(XZ)
    for args in writers:
        run(*args, "--page-size", str(page), "--set-rpath", pad(base,800), exe)
        assert roundtrip(exe) == before
        run(Q,STRIP,exe)
        assert roundtrip(exe) == before
        run(*args, "--set-rpath", pad(base,width), exe)
    stage.rename(moved)
    exe,lib=moved/"bin/xz",moved/"lib/liblzma.so.5"
    actual = run(Q, Path(libc)/"ld-linux-x86-64.so.2","--list",exe).stdout.decode()
    chosen = next(l.split("=>",1)[1].split(" (0x")[0].strip() for l in actual.splitlines() if "liblzma.so.5 =>" in l)
    assert Path(chosen).resolve() == lib.resolve() and roundtrip(exe) == before
    lib.unlink()
    missing = run(Q,exe,"-zc",data=payload,check=False)
    assert missing.returncode != 0 and b"liblzma.so.5" in missing.stderr
    return dict(moved=layout(exe), compressed_sha256=before, origin_provider="lib/liblzma.so.5",
                withdrawn_status=missing.returncode, withdrawn_stderr=missing.stderr.decode().replace(str(moved),"$MOVED"))


def bootstrap(d, tools, sdk, libc):
    old = rpath(tools["lean"], BOOT)
    assert old == rpath(tools["cpp"], BOOT)
    out = dict(source=layout(BOOT), initial_rpath=old, needed=query_boot(BOOT), phases={})
    for page,width in [(8192,1600),(65536,16000)]:
        first, second = pad(old,800), pad(old,width)
        (d/"target").write_text(second)
        for writer in ["lean","cpp"]:
            plain=d/f"{page}-{writer}"
            stripped=plain.with_suffix(".stripped")
            run(tools[writer],"--page-size",str(page),"--set-rpath",first,"--output",plain,BOOT)
            run(Q,STRIP,"-o",stripped,plain)
            for trim,f in [(False,plain),(True,stripped)]:
                key=f"{page}-{writer}-{'stripped' if trim else 'plain'}"
                assert rpath(tools["lean"],f)==first
                query_boot(f)
                stage=run(sdk,"-DwarningAsError=true","--run",Path(__file__).with_name("Stage.lean"),f,d/"target").stdout.decode().strip()
                data=out["phases"][key]=dict(source=layout(f),stage=stage,second={})
                original=sha(f)
                for name,tool in tools.items():
                    if not trim and name=="cpp" and writer=="lean":
                        continue
                    dest=d/"publication"
                    dest.write_bytes(b"untouched\n")
                    dest.chmod(0o755)
                    p=run(tool,"--set-rpath",second,"--output",dest,f,check=False)
                    assert sha(f)==original
                    rec=data["second"][name]=dict(status=p.returncode,stdout=p.stdout.decode(),
                                                  stderr=p.stderr.decode(),destination_sha256=sha(dest))
                    if name=="lean" and writer=="lean" and trim:
                        reason="unbacked runtime table" if page==8192 else "missing or ambiguous runtime LOAD"
                        assert p.returncode==1 and reason.encode() in p.stderr and reason in stage
                        assert dest.read_bytes()==b"untouched\n"
                    else:
                        assert p.returncode==0 and rpath(tools["lean"],dest)==second
                        query_boot(dest)
                        if trim and writer=="lean" and name in ("cpp","repair"):
                            rec["real_editor_workload"]=xz_work(d/(key+"-"+name),[[Q,dest]],libc,page,width)
    return out


def main():
    lean,cpp,repair,sdk,repo,destination=map(Path,sys.argv[1:])
    tools=dict(lean=lean,cpp=cpp,repair=repair)
    assert sha(lean)==NATIVE
    libc=rpath(lean,XZ).split(":")[-1]
    linker=Path(libc)/"ld-linux-x86-64.so.2"
    sources=[Q,STRIP,BOOT,XZ,LIB,linker]
    manifest={str(f):source(f) for f in sources}
    with tempfile.TemporaryDirectory(prefix="patchelf-x86-pack-replay.") as tmp:
        d=Path(tmp)
        result=dict(selected=LEAN,upstream=CPP, tools={n:sha(f) for n,f in tools.items()},sources=manifest,
                    card=bootstrap(d,tools,sdk,libc), xz=dict(source=layout(XZ),profiles={}))
        for name in ["lean","cpp"]:
            for page,width in [(8192,1600),(65536,16000)]:
                key=f"{page}-{name}"
                result["xz"]["profiles"][key]=xz_work(d/("xz-"+key),[[tools[name]]],libc,page,width)
    assert all(sha(f)==manifest[str(f)]["sha256"] for f in sources)
    refs=[(CPP,s) for s in ["tests/strip-gap-rewrite.sh","tests/executable-page-growth.sh","src/patchelf.cc","src/patchelf.h","src/elf.h"]]
    refs += [(LEAN,s) for s in ["editor/Editor/Dynamic.lean","editor/Editor/Header.lean"]]
    result["git_sources"]={r+":"+s:digest(run("git","-C",repo,"show",r+":"+s).stdout) for r,s in refs}
    result["replay"]={f:sha(Path(__file__).with_name(f)) for f in ["Stage.lean","package.py"]}
    destination.write_bytes(gzip.compress((json.dumps(result,indent=2,sort_keys=True)+"\n").encode(),mtime=0))


if __name__=="__main__":
    main()
