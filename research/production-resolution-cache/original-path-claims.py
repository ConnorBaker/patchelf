"""Replay changed cached paths on the four upstream AArch64 GNU fixtures."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SELECTED = ROOT/"theory/.lake/build/bin/patchelf-theory"
elf = runpy.run_path(str(HERE/"package-observation.py"))
run = subprocess.run


def fields(src, old):
    head, stride, sections = elf["sections"](src)
    pool, = [s for s in sections if s[1:3] == (3,2) and old in src[s[4]:s[4]+s[5]]]
    syms, = [s for s in sections if s[1] == 2]
    strs = sections[syms[6]]
    labels = src[strs[4]:strs[4]+strs[5]]
    row, = [k for k in range(syms[4],syms[4]+syms[5],syms[9])
            if labels[struct.unpack_from("<I",src,k)[0]:].split(b"\0",1)[0] == b"completed.0"]
    return head, stride, sections, pool, row


def alternative(mid, old, name, watch):
    b = bytearray(mid)
    head,stride,sections,pool,row = fields(b,old)
    load, = [k for k,p in elf["rows"](b) if p[0] == 1 and p[2] == p[3] == 0]
    end, = struct.unpack_from("<Q",b,load+32)
    start = (end+15)//16*16
    raw = b[pool[4]:pool[4]+pool[5]] + name + b"\0"
    assert not any(b[start:start+len(raw)]) and (end-1)//4096 == (start+len(raw)-1)//4096
    b[start:start+len(raw)] = raw
    struct.pack_into("<QQ",b,load+32,start+len(raw),start+len(raw))
    struct.pack_into("<QQQ",b,head+sections.index(pool)*stride+16,start,start,len(raw))
    dynamic, = [s for s in sections if s[1] == 6]
    update = {5:start,10:len(raw),29:pool[5]}
    for pos in range(dynamic[4],dynamic[4]+dynamic[5],16):
        tag, = struct.unpack_from("<Q",b,pos)
        if tag in update:
            struct.pack_into("<Q",b,pos+8,update[tag])
    # The former pool no longer defines the watched symbol. The freed header
    # describes that same one-byte object at its original mapped address.
    va = pool[3]+watch-pool[4]
    assert struct.unpack_from("<Q",b,row+8)[0] == va
    struct.pack_into("<H",b,60,len(sections)+1)
    struct.pack_into("<IIQQQQIIQQ",b,head+len(sections)*stride,0,1,2,va,watch,1,0,0,1,0)
    struct.pack_into("<H",b,row+6,len(sections))
    return b


def live_carriers(work, lib, program, original=None):
    probe = work/"mapped.so"
    if not probe.exists():
        source = r"""#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
static void show(const char *label, const unsigned char *b, size_t size) {
    fputs(label,stdout);
    for (size_t j=0; j<size; ++j) printf("%02x",b[j]);
    putchar(10);
}
static int notes(struct dl_phdr_info *i, size_t len, void *unused) {
    if (*i->dlpi_name) return 0;
    for (int k = 0; k < i->dlpi_phnum; ++k) {
        const ElfW(Phdr) *p = i->dlpi_phdr+k;
        if (p->p_type != PT_NOTE) continue;
        const unsigned char *b = (void *)(i->dlpi_addr + p->p_vaddr);
        show("mapped ",b,p->p_memsz);
    }
    const char *va = getenv("PATCHED_ELF_WATCH_VA");
    if (va) show("fixed ",(void *)(i->dlpi_addr+strtoul(va,0,10)),strtoul(getenv("PATCHED_ELF_WATCH_SIZE"),0,10));
    return 1;
}
__attribute__((constructor)) static void inspect(void) { dl_iterate_phdr(notes,0); }
"""
        run(["cc","-shared","-fPIC","-x","c","-","-o",probe],input=source.encode(),check=True)
    program.chmod(0o755)
    env = dict(os.environ,LD_PRELOAD=str(probe),LD_LIBRARY_PATH=str(lib))
    if original:
        env.update(PATCHED_ELF_WATCH_VA=str(original[0]),PATCHED_ELF_WATCH_SIZE=str(original[1]))
    process = run([program],env=env,capture_output=True)
    assert process.returncode == 46, process.stderr
    label = b"fixed " if original else b"mapped "
    return [bytes.fromhex(row[len(label):].decode()) for row in process.stdout.splitlines() if row.startswith(label)]


def nominal_readings(file):
    b = file.read_bytes()
    return [b[p[2]:p[2]+p[5]] for _,p in elf["rows"](b) if p[0] == 4]


def historical_callers(editor, work, lib, src, alias, nominal, prefix):
    # Both the direct replacement and its indirect dependency must load.
    (lib/"libqux.so").symlink_to("libfoo.so")
    old = subprocess.check_output([editor,"--print-rpath",src])
    needed = subprocess.check_output([editor,"--print-needed",src]).splitlines()
    assert needed.count(b"libfoo.so") == 1 and b"libqux.so" not in needed
    replaced = [b"libqux.so" if n == b"libfoo.so" else n for n in needed]
    for args, path, names in [(["--remove-rpath"], b"\n", needed),
                              (["--replace-needed","libfoo.so","libqux.so"], old, replaced)]:
        for before in [src,alias]:
            out = work/"historical-output"
            out.unlink(missing_ok=True)
            run([editor,*args,"--output",out,before],check=True)
            assert subprocess.check_output([editor,"--print-rpath",out]) == path
            assert subprocess.check_output([editor,"--print-needed",out]).splitlines() == names
            disk = nominal_readings(out)
            mapped = live_carriers(work,lib,out)
            if before == src:
                assert disk == mapped == [prefix]
            else:
                assert disk == [nominal] and mapped == [prefix+bytes(len(nominal)-len(prefix))]
            print(f"{args[0]} {before.name}: disk={len(disk[0])}, live={len(mapped[0])}, "
                  f"foreign={len(prefix)}, guest=46")


def filtered_extents(editor, work, lib, source, slot, prefix):
    """Make the last file record foreign while retaining the mapped cache record."""
    raw = bytearray(source.read_bytes())
    file_start, = struct.unpack_from("<Q",raw,slot+8)
    type_at = file_start+len(prefix)+8
    assert struct.unpack_from("<I",raw,type_at) == (0x63a86cb6,)
    struct.pack_into("<I",raw,type_at,0x63a86cb7)
    src = work/"foreign-file-record"
    src.write_bytes(raw)
    nominal = nominal_readings(src)
    assert nominal != live_carriers(work,lib,src) == nominal_readings(source)
    expected = subprocess.check_output([editor,"--print-rpath","--print-needed",src])
    for args in (["--remove-rpath"],["--remove-needed","libc.so.6"]):
        plain, printed = work/"filtered",work/"filtered-printed"
        assert subprocess.check_output([editor,*args,"--output",plain,src]) == b""
        assert subprocess.check_output([editor,"--print-rpath","--print-needed",*args,"--output",printed,src]) == expected
        assert plain.read_bytes() == printed.read_bytes() and src.read_bytes() == raw
        assert nominal_readings(plain) == nominal and live_carriers(work,lib,plain) == [prefix]
        path,*needed = expected.splitlines()
        lines = [b"",*needed] if args == ["--remove-rpath"] else [path,*(n for n in needed if n != b"libc.so.6")]
        assert subprocess.check_output([editor,"--print-rpath","--print-needed",plain]).splitlines() == lines
        if args == ["--remove-rpath"]:
            run([editor,"--build-resolution-cache","--output",printed,plain],check=True,capture_output=True)
            assert nominal_readings(printed) == nominal and live_carriers(work,lib,printed) == [prefix]
    print(f"two ordinary filters preserve {len(nominal[0])} nominal and {len(prefix)} mapped bytes; guest exits 46")


def exercise(suite, work, candidate, previous=None, historical=None, geometry=False, filtered=None):
    if historical:
        assert hashlib.sha256(historical.read_bytes()).hexdigest() == "890cecae7342c16def5d2220e49eef222c5fcc21f4a599fd210766014494b554", "expected the 864961899 AArch64 native"
    tests = work/"tests"
    tests.mkdir()
    (work/"src").mkdir()
    capture = work/"src/patchelf"
    capture.write_text("""#!/usr/bin/env python3
import os, sys
from pathlib import Path
args = sys.argv[1:]
if len(args) == 3 and args[:2] == ["--set-rpath", os.environ["REQUESTED"]] and Path(args[2]).resolve() == Path(os.environ["REQUESTER"]):
    sys.exit(86)
os.execv(os.environ["PRODUCER"], [os.environ["PRODUCER"], *args])
""")
    capture.chmod(0o755)
    for file in ["main","main-emit-relocs","libfoo.so","libbar.so"]:
        shutil.copy2(suite/file,tests)
    build = runpy.run_path(str(HERE/"replay-build.py"))
    env = build["environment"](work)
    entries = [HERE/"CachedPath.lean",HERE/"OccurrenceErase.lean",ROOT/"theory/ElfTheory/FirstPath.lean"]
    if geometry:
        entries.extend(HERE/(r+".lean") for r in ["ErasureTransport","IndependentFile","SectionZero"])
    build["build"](work,env,entries)
    def inspect(base,src,name,watch,kind):
        settings = dict(env,ELF_CLAIMS_INPUT=str(src),ELF_CLAIMS_BASE=str(base),
                        ELF_CLAIMS_NAME=os.fsdecode(name),ELF_CLAIMS_POS=str(watch),ELF_CLAIMS_KIND=kind)
        run(["lean",HERE/"OriginalPathClaimsCheck.lean"],env=settings,check=True)
        if kind in ("alternative","same-occurrences"): return
        mid = Path(str(src)+".mid")
        dest = work/"out"
        expected = Path(str(src)+".expected")
        current = kind not in ("redirect","conflict")
        editors = [(SELECTED,True)]
        trial = candidate/".lake/build/bin/patchelf-theory"
        if not trial.samefile(SELECTED): editors.append((trial,True))
        if previous: editors.append((previous,False))
        for editor,has_invalidation in editors:
            for before,ok in [(src,current and has_invalidation),(mid,kind != "conflict")]:
                dest.write_bytes(b"untouched")
                argv = run([editor,"--print-rpath","--set-rpath",name,"--output",dest,before],capture_output=True)
                assert argv.stdout == old+b"\n" and (argv.returncode == 0) == ok
                assert dest.read_bytes() == (expected.read_bytes() if ok else b"untouched")
            if kind in ("stock","conflict","neighbor"):
                by_source = []
                for before,ok in [(src,has_invalidation),(mid,True)]:
                    results = []
                    for args in [["--shrink-rpath","--allowed-rpath-prefixes","/unused"],["--set-rpath",""]]:
                        dest.write_bytes(b"untouched")
                        q = run([editor,*args,"--output",dest,before],capture_output=True)
                        assert (q.returncode == 0) == ok
                        results.append(dest.read_bytes())
                    assert results[0] == results[1]
                    by_source.append(results[0])
                if has_invalidation: assert by_source[0] == by_source[1]
            if kind != "redirect":
                run([editor,"--remove-rpath","--output",dest,src],check=True)
                assert subprocess.check_output([editor,"--print-rpath",dest]) == b"\n"
        resource = "yes" if kind in ("stock","neighbor") else "no"
        run(["lake","env","lean","--run",HERE/"ChangedPathSourceCheck.lean",src,name,resource],
            cwd=candidate,check=True)
    for suffix,file,tail in [("","main-stale","libsC"),("-edits","main-set","libsC"),
                             ("-stale","main-unresolved","empty"),("-symtab","main",None)]:
        script = "build-resolution-cache"+suffix
        shutil.copy2(suite/(script+".sh"),tests)
        folder = tests/"scratch"/script
        src = folder/file
        new = os.fsencode(folder/tail) if tail else os.fsencode(folder/"libs")+b":"+os.fsencode(folder/"libs-padding-to-grow-dynstr-xxxxxxxxxxxxxxxxxxxx")
        # Stop the unmodified script immediately before this exact argv. A
        # successful current setter would otherwise overwrite its own input.
        settings = dict(os.environ,REQUESTER=str(src),REQUESTED=os.fsdecode(new),PRODUCER=str(historical or SELECTED))
        result = run(["sh","-ex",script+".sh"],cwd=tests,env=settings,capture_output=True)
        assert result.returncode == 86, result.stderr
        old = subprocess.check_output([SELECTED,"--print-rpath",src]).rstrip(b"\n")
        raw = src.read_bytes()
        _,_,sections,pool,row = fields(raw,old)
        start = raw.index(old,pool[4],pool[4]+pool[5])
        changed = next((i for i,(a,b) in enumerate(zip(old,new)) if a != b),len(old))
        inspect(src,src,new,start+changed,"stock" if tail else "growth")
        if suffix != "-edits": continue
        (slot,ph), = [(k,p) for k,p in elf["rows"](raw) if p[0] == 4]
        packet, = [s for s in sections if s[1] == 7 and b"NixOS" in raw[s[4]:s[4]+s[5]]]
        nominal = raw[ph[2]:ph[2]+ph[5]]
        alias = work/"redirect"
        copied = bytearray(raw+nominal)
        struct.pack_into("<Q",copied,slot+8,len(raw))
        alias.write_bytes(copied)
        inspect(alias,alias,new,start+changed,"redirect")
        unsound = Path(str(alias)+".expected")
        prefix = nominal[:-packet[5]]
        if filtered:
            filtered_extents(filtered,work,folder/"libsC",alias,slot,prefix)
        assert live_carriers(work,folder/"libsC",src) == live_carriers(work,folder/"libsC",alias) == [nominal]
        assert nominal_readings(src) == nominal_readings(alias) == nominal_readings(unsound) == [nominal]
        assert live_carriers(work,folder/"libsC",unsound) == [prefix+bytes(packet[5])]
        assert live_carriers(work,folder/"libsC",Path(str(src)+".expected")) == [prefix]
        if geometry:
            measure = runpy.run_path(str(HERE/"measure-construction.py"))["measure"]
            print(measure(work,env,["DedicatedResources","SharedRealization","IndependentFile","SectionZero","ErasureTransport"]))
            run(["lean","-DwarningAsError=true","--run",HERE/"ErasureTransportCheck.lean",src,alias,work/"geometry"],env=env,check=True)
            watch = (ph[3]+len(prefix),packet[5])
            original_record = nominal[len(prefix):]
            assert live_carriers(work,folder/"libsC",src,watch) == [original_record]
            for label in ["stock","split"]:
                for key in ["ordinary","shared","positive"]:
                    candidate_file = work/"geometry"/label/key
                    assert live_carriers(work,folder/"libsC",candidate_file,watch) == [original_record if key == "positive" else bytes(len(original_record))]
            print("original virtual address read in all six guests, all exit 46")
        if historical:
            historical_callers(historical,work,folder/"libsC",src,alias,nominal,prefix)
        rebound = work/"rebound"
        good = bytearray(Path(str(src)+".expected").read_bytes()+nominal)
        struct.pack_into("<Q",good,slot+8,len(raw))
        rebound.write_bytes(good)
        inspect(alias,rebound,new,start+changed,"same-occurrences")
        assert nominal_readings(rebound) == nominal_readings(Path(str(src)+".expected")) == [prefix]
        assert live_carriers(work,folder/"libsC",rebound) == [prefix]
        for skip,kind in enumerate(["conflict","neighbor"]):
            pos = start+changed+skip
            obj = work/kind
            b = bytearray(raw)
            struct.pack_into("<HQQ",b,row+6,sections.index(pool),pool[3]+pos-pool[4],1)
            obj.write_bytes(b)
            inspect(src,obj,new,pos,kind)
            if skip: continue
            alt = work/"alternative"
            alt.write_bytes(alternative(Path(str(obj)+".mid").read_bytes(),old,new,pos))
            alt.chmod(0o755)
            assert alt.read_bytes()[pos] == b[pos] == ord("A")
            inspect(obj,alt,new,pos,"alternative")
            # Supply only the indirect library. RUNPATH still elects direct foo.
            indirect = work/"indirect"
            indirect.mkdir()
            shutil.copy2(tests/"libbar.so",indirect)
            guest = dict(os.environ,LD_LIBRARY_PATH=str(indirect))
            listing = run(["ldd",alt],env=guest,check=True,capture_output=True).stdout
            assert os.fsencode(folder/"libsC/libfoo.so") in listing and run([alt],env=guest).returncode == 46
            obj.chmod(0o755)
            main_va, = [int(line.split()[1],16) for line in subprocess.check_output(
                ["readelf","-sW",obj],text=True).splitlines() if line.split()[-1:] == ["main"]]
            address = pool[3]+pos-pool[4]
            for file in [obj,alt]:
                gdb = run(["gdb","-q","-nx","-batch","-iex","set debuginfod enabled off",
                           "-ex","set disable-randomization off","-ex","start",
                           "-ex",f"p/x *(unsigned char*)((char*)&main + {address-main_va})",file],
                          env=guest,capture_output=True,check=True)
                assert b"$1 = 0x41" in gdb.stdout, gdb.stdout


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("suite",type=Path,help="configured and compiled upstream tests directory")
    cli.add_argument("--candidate",type=Path,default=ROOT/"theory",help="additional ordinary theory build and matching source proof")
    cli.add_argument("--previous",type=Path,help="frozen pre-invalidation native (e7b9dc4ec) for historical refusal checks")
    cli.add_argument("--historical-callers",type=Path,help="pinned 864961899 AArch64 native for REMOVE and REPLACE carrier observations")
    cli.add_argument("--resource-geometry",action="store_true",help="compare certified carrier resources and live reads at the original address")
    cli.add_argument("--filtered-command",type=Path,help="check independent file and mapped extents on both ordinary removals")
    args = cli.parse_args()
    with TemporaryDirectory(prefix="elf-original-path-") as directory:
        exercise(args.suite.resolve(),Path(directory),args.candidate.resolve(),
                 args.previous.resolve() if args.previous else None,
                 args.historical_callers.resolve() if args.historical_callers else None,args.resource_geometry,
                 args.filtered_command.resolve() if args.filtered_command else None)
