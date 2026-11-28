"""Run the original GNU i386 JMP_SLOT and its earlier-write alias through ordinary first SET."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import resource
import runpy
import shutil
import signal
import struct
import subprocess
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
Elf = runpy.run_path(str(HERE/"replay.py"))["Elf"]
FIXTURES = ROOT/"tests/no-rpath-prebuild"
ARCHIVE = ROOT/"research/cleanup/20261121/i386-standalone-set/sources-and-evidence.tar.gz"


def run(*args, status=0):
    env = {k:v for k,v in os.environ.items() if not k.startswith(("LD_","QEMU_"))}
    r = subprocess.run(args, env=env, capture_output=True, timeout=20)
    assert r.returncode == status, (args,r.returncode,r.stdout,r.stderr)
    return r.stdout,r.stderr


def resources(file):
    e = Elf(file.read_bytes())
    _, dyn = e.program(2)
    rows = {}
    for tag,value in struct.iter_unpack("<II",e.data[dyn[1]:dyn[1]+dyn[4]]):
        if tag==0:
            break
        rows[tag] = value
    def read(va,size):
        # This Linux guest has 4 KiB pages. A later LOAD can replace a page of
        # the extended RX segment with a different file page at the same VA.
        owners = [p for _,p in e.programs if p[0]==1 and p[2]//4096 <= va//4096
                  and (va+size-1)//4096 <= (p[2]+p[5]-1)//4096]
        last = owners[-1]
        assert last[6]&4 and last[2] <= va and va+size <= last[2]+last[4]
        at = last[1]+va-last[2]
        return e.data[at:at+size]
    rel = read(rows[17],rows[18])
    plt = read(rows[23],rows[2])
    assert rows[19] == 8 and rows[20] == 17 and len(rel)==8
    dest,info = struct.unpack_from("<II",plt)
    assert (dest,info) == (0x8049644,0x107)
    symbol = read(rows[6]+rows[11]*(info>>8),rows[11])
    name,value,size,_,_,owner = struct.unpack("<IIIBBH",symbol)
    assert read(rows[5]+name,5) == b"puts\0" and (value,size,owner)==(0,0,0)
    old, = struct.unpack("<I",read(dest,4))
    stub = read(old,10)
    assert old==0x80482f6 and stub==bytes.fromhex("68 00 00 00 00 e9 e0 ff ff ff")
    return rel,plt,old,stub


def notes(file):
    e = Elf(file.read_bytes())
    named = []
    for name in [b".note.ABI-tag", b".note.gnu.build-id"]:
        _,s = e.section(name)
        named.append(e.data[s[4]:s[4]+s[5]])
    return named,[e.data[p[1]:p[1]+p[4]] for _,p in e.programs if p[0]==4]


def guest_kit(work):
    qemu,guest = work/"qemu", work/"root"
    loader = guest/"lib/ld-linux.so.2"
    loader.parent.mkdir(parents=True)
    provider = work/"original-libc.so"
    base = "kit/cross-i386/prefix/usr/i686-linux-gnu/lib/"
    with tarfile.open(ARCHIVE) as kit:
        for member,target in [("kit/usr/bin/qemu-i386-static",qemu),(base+"ld-linux.so.2",loader),(base+"libc.so.6",provider)]:
            with kit.extractfile(member) as inp, target.open("wb") as out:
                shutil.copyfileobj(inp,out)
            target.chmod(0o755)
    return qemu, guest, loader, provider


def compare(tool, work, broad, reference):
    qemu, guest, loader, provider = guest_kit(work)
    guest_run = [qemu,"-L",guest]
    for abi,path,kernel,libc in [("hurd","/lib/ld.so","Hurd","libc.so.0.3"),
                                  ("kfreebsd","/lib/ld.so.1","FreeBSD","libc.so.0.1")]:
        source = FIXTURES/f"no-rpath-{abi}-i386"
        assert f"OS: {kernel},".encode() in run("readelf","-nW",source)[0]
        assert f"[{libc}]".encode() in run("readelf","-dW",source)[0]
        _,err = run(*guest_run,source,status=255)
        assert path.encode() in err and b"No such file" in err
    def execute(file, mode, search=None, missing=False, needed="libc.so.6"):
        for eager in [[],["-E","LD_BIND_NOW=1"]]:
            expected = 127 if missing else -signal.SIGSEGV if mode=="alias" and not eager else 0
            output,err = run(*guest_run,*eager,*(["-E",f"LD_LIBRARY_PATH={search}"] if search else []),file,status=expected)
            if expected==0:
                assert output==b"Hello world\n"
            if missing:
                assert (needed+": cannot open shared object file").encode() in err

    stock = FIXTURES/"no-rpath-i386"
    assert resources(stock)[0] == struct.pack("<II",0x8049634,0x206)
    for mode,dest in [("stock",0x8049634),("neighbor",0x8049650),("alias",0x8049644)]:
        stage = work/(mode+"-original-install")
        providers = stage/"providers"
        providers.mkdir(parents=True)
        (providers/"libc.so.6").symlink_to(provider)
        src,out = stage/"client",stage/"edited"
        b = bytearray(stock.read_bytes())
        struct.pack_into("<I",b,0x298,dest)
        src.write_bytes(b)
        src.chmod(0o755)
        rs = resources(src)
        if mode=="stock":
            auxv = run(*guest_run,"-E",f"LD_LIBRARY_PATH={providers}","-E","LD_SHOW_AUXV=1",src)[0]
            assert next(line.split() for line in auxv.splitlines() if line.startswith(b"AT_PAGESZ:"))[-1] == b"4096"
        execute(src,mode,providers)
        execute(src,mode,missing=True)
        refused = mode=="alias" and not broad
        run(tool,"--set-rpath","$ORIGIN/providers","--output",out,src,status=int(refused))
        if refused:
            assert not out.exists()
            continue
        assert resources(out)==rs
        assert run(tool,"--print-rpath","--print-needed",out)[0]==b"$ORIGIN/providers\nlibc.so.6\n"
        moved = work/(mode+"-relocated-install")
        stage.rename(moved)
        client = moved/out.name
        selected = moved/"providers/libc.so.6"
        assert str(selected).encode() in run(*guest_run,loader,"--list",client)[0]
        execute(client,mode)
        selected.unlink()
        execute(client,mode,missing=True)
        if reference and mode=="stock":
            named,carriers = notes(stock)
            assert carriers==[b"".join(named)]
            needed = "libprivate.so.7"
            for before,search in [(stock,selected.parent),(client,None)]:
                assert notes(before)==(named,carriers)
                renamed = moved/("next-"+before.name)
                edit = [reference,"--replace-needed","libc.so.6",needed,"--output",renamed]
                if broad and before==client:
                    _,err = run(*edit,before,status=-signal.SIGABRT)
                    assert b"lastReplaced + 1 < shdrs.size()" in err and not renamed.exists()
                    # Only move the unallocated static string table behind .dynstr.
                    data = bytearray(before.read_bytes())
                    row,s = Elf(data).section(b".strtab")
                    assert (s[2],s[3],s[8])==(0,0,1)
                    struct.pack_into("<I",data,row+16,len(data))
                    data.extend(data[s[4]:s[4]+s[5]])
                    before = moved/"later-static-table"
                    before.write_bytes(data)
                    before.chmod(0o755)
                    assert notes(before)==(named,carriers) and resources(before)==rs
                run(*edit,before)
                assert notes(renamed)==(named,named) and resources(renamed)==rs
                assert run(reference,"--print-needed",renamed)[0]==(needed+"\n").encode()
                library = selected.with_name(needed)
                library.symlink_to(provider)
                execute(renamed,mode,search)
                discovery = ["-E",f"LD_LIBRARY_PATH={search}"] if search else []
                _,versions = run(*guest_run,*discovery,"-E","LD_DEBUG=versions",renamed)
                assert (f"checking for version `GLIBC_2.0' in file {library} [0] "
                        f"required by file {renamed}").encode() in versions
                library.unlink()
                execute(renamed,mode,search,missing=True,needed=needed)
    print(sha256(tool.read_bytes()).hexdigest(), "stock and neighbor relocated; earlier alias", "retained" if broad else "refused")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tool",type=Path)
    parser.add_argument("--reference",type=Path,help="exercise the following pinned upstream dependency rename")
    parser.add_argument("--broad",action="store_true",help="compare the broader preserved-success editor")
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix="elf-i386-startup-") as w:
        compare(args.tool.resolve(),Path(w),args.broad,args.reference)
