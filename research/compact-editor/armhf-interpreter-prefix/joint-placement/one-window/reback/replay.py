"""Rebind a GNU i386 executable's final writable LOAD backing while retaining its virtual origin."""
from hashlib import sha256
from pathlib import Path
import json
import resource
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
s = runpy.run_path(str(HERE.parent / "subscriptions.py"))
other = runpy.run_path(str(HERE.parent / "eof-backing/replay.py"))
Elf, interp, path = s["E"], s["I"], s["P"]


def reback(src, full=True):
    e = Elf(src)
    (pool_at, n), names = e.strings()
    assert names == [(1, "libc.so.6")] and src[pool_at:pool_at+n].find(path+b"\0") < 0
    (ph, load), = [(p,r) for p,r in e.programs if r[0] == 1 and r[6] & 2]
    off, va, _, size, mem = load[1:6]
    page, low = 4096, off % 4096
    assert va % page == low and 0 < size < mem and low + mem < page
    base = (len(src)+page-1)//page*page
    start = base + low
    prefix = page if full else low + mem + 1
    raw, pool = interp+b"\0", src[pool_at:pool_at+n]+path+b"\0"
    # Freeze the original winning file-page prefix and initialized data BEFORE any header amendments.
    backup = src[off-low:off+size]
    pos, addr = base + prefix, va - low + prefix
    out = bytearray(src) + bytes(base-len(src)) + backup + bytes(prefix-len(backup)) + raw + pool
    delta = start - off
    isec = e.section(b".interp")[1]
    psec = e.section(b".dynstr")[1]
    for h,r in e.sections:
        if r == isec:
            struct.pack_into("<3I",out,h+12,addr,pos,len(raw))
        elif r == psec:
            struct.pack_into("<3I",out,h+12,addr+len(raw),pos+len(raw),len(pool))
        elif r[2] & 2 and va <= r[3] and r[3]+r[5] <= va+mem:
            assert r[4]-off == r[3]-va and (r[1] == 8 or r[4]+r[5] <= off+size)
            struct.pack_into("<I",out,h+16,r[4]+delta)
    for h,r in e.programs:
        if h == ph:
            struct.pack_into("<I",out,h+4,start)
            struct.pack_into("<II",out,h+16,len(out)-start,len(out)-start)
        elif r[0] == 3:
            struct.pack_into("<5I",out,h+4,pos,addr,addr,len(raw),len(raw))
        elif r[4] and off <= r[1] and r[1]+r[4] <= off+size:
            assert r[2]-va == r[1]-off
            struct.pack_into("<I",out,h+4,r[1]+delta)
    _,dyn = e.section(b".dynamic")
    words = [(29,n)]
    for t,v in struct.iter_unpack("<II",src[dyn[4]:dyn[4]+dyn[5]]):
        if not t:
            break
        words.append((t,addr+len(raw) if t == 5 else len(pool) if t == 10 else v))
    data = b"".join(struct.pack("<II",*row) for row in words)
    assert len(data)+8 <= dyn[5] and src[dyn[4]+len(data):dyn[4]+len(data)+8] == bytes(8)
    out[dyn[4]+delta:dyn[4]+delta+len(data)] = data
    return bytes(out)


def enrolled_byte(src, addr):
    e = Elf(src)
    b = bytearray(s["byte_reader"](src,addr))
    row = e.section(b".symtab")[1][4]+46*16
    assert b[row+12] == 1 and b[row+8:row+12] == bytes(4)
    struct.pack_into("<II",b,row+4,addr,1)
    struct.pack_into("<H",b,row+14,0xfff1)
    return bytes(b)


def check(editor, qemu, loader, libc, work):
    stock = (HERE.parents[5]/"tests/no-rpath-prebuild/no-rpath-i386").read_bytes()
    assert sha256(stock).hexdigest() == s["api"]["comparators"]["parent"]["SOURCE"]
    assert sha256(editor.read_bytes()).hexdigest() == s["api"]["NATIVE"]
    (work/"lib").mkdir()
    (work/"foo").mkdir()
    shutil.copy2(loader,work/"lib/ld-linux.so.2")
    (work/"lib/ld-linux-aarch64.so.1").symlink_to("ld-linux.so.2")
    shutil.copy2(libc,work/"foo/libc.so.6")
    results = {}
    for label,src,wanted in [
        ("stock",stock,(0,0,0)), ("three",other["guest_source"](stock),(0,0,0)),
        ("four",other["guest_source"](stock,True),(0,0,0)),
        ("section-offset-high",enrolled_byte(stock,0x8048021),(15,15,15)),
        ("next-zero",enrolled_byte(stock,0x804965d),(0,0,47)),
        ("aliased-interp-offset",enrolled_byte(stock,0x8049058),(52,52,52)),
        ("store-through-dt-strtab",other["perm"](stock,False),(-11,77,77)),
        ("make-read-only-then-store",other["perm"](stock,True),(-11,-11,-11)),
    ]:
        if label in ("three","four"):
            original, issued = work/"source", work/"dest"
            original.write_bytes(src)
            issued.write_bytes(b"prior")
            r = subprocess.run([editor,"--page-size","4096","--set-interpreter",interp,"--set-rpath",path,
                                "--output",issued,original],capture_output=True)
            assert r.returncode == 1 and r.stderr == b"patchelf: no private LOAD-backed interpreter range\n"
            assert issued.read_bytes() == b"prior"
        whole = reback(src)
        cases = [("original",src),("page",whole),("short",reback(src,False))]
        if label == "aliased-interp-offset":
            bad = bytearray(whole)
            bad[8192:8192+1336] = whole[:1336]
            cases.append(("copy-after-repair",bad))
            wanted += (0,)
        for (kind,out),status in zip(cases,wanted,strict=True):
            f = work/"run"
            f.write_bytes(out)
            f.chmod(0o755)
            cmd = [qemu,"-L",work,*(["-E","LD_LIBRARY_PATH=/foo"] if kind=="original" else []),f]
            g = subprocess.run(cmd,capture_output=True,timeout=15,cwd=work)
            assert (g.returncode,g.stdout) == (status,b"Hello world\n" if label=="stock" else b""),g
            assert status == -11 or not g.stderr,g
            if kind != "original":
                e,old = Elf(out),Elf(src)
                assert e.interp() == interp and e.strings()[1] == [(29,path.decode()),(1,"libc.so.6")]
                assert subprocess.check_output([editor,"--print-needed","--print-interpreter","--print-rpath",f]) == interp+b"\n"+path+b"\nlibc.so.6\n"
                assert len(old.programs) == len(e.programs) == 8 and src[28:36] == out[28:36]
                assert [r[6] for _,r in old.programs] == [r[6] for _,r in e.programs]
                for (h,r),(k,t) in zip(old.sections,e.sections,strict=True):
                    assert h == k
                    if r[1] not in (0,8,6) and r not in (old.section(b".interp")[1],old.section(b".dynstr")[1]):
                        assert src[r[4]:r[4]+r[5]] == out[t[4]:t[4]+t[5]]
                assert sum(a != b for a,b in zip(src,out)) == 33
            results[f"{label}/{kind}"] = [len(out),sha256(out).hexdigest(),status]
    return results


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with tempfile.TemporaryDirectory(prefix="i386-rw-backing-") as tmp:
        print(json.dumps(check(*(Path(p).resolve() for p in sys.argv[1:]),Path(tmp)),indent=2))
