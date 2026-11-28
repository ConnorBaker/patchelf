"""Run a shorter interpreter through first RUNPATH, relocation and a real dependency change."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import runpy
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT/"theory/tests"))
import first_runpath as package
rows = runpy.run_path(str(ROOT/"research/denotation/tests/growth/needed-prefix.py"))["rows"]
alias = runpy.run_path(str(ROOT/"research/production-cli-parity/interpreter-path/glibc-loader-alias/replay.py"))


def sources(work, old, new):
    lib = work/"build"
    lib.mkdir()
    package.build(lib,package.ZLIB)
    section_byte = len(os.fsencode(new))+1
    binary = work/"linked"
    package.run("cc","-fPIC","-no-pie","-Wl,-z,norelro,-z,max-page-size=65536,-z,common-page-size=65536,"
                "-z,noseparate-code,--hash-style=both,--spare-dynamic-tags=5,-z,lazy",
                "-Wl,--dynamic-linker="+str(old),f"-Wl,--defsym,original_slack=ABSOLUTE(ADDR(.interp)+{section_byte})",
                "-DORIGINAL_INTERPRETER="+json.dumps(str(old)),"-I"+str(lib),HERE/"fitting-package.c",lib/package.OLD,
                "-ldl","-o",binary)
    assert b"BIND_NOW" not in package.run("readelf","-dW",binary).stdout
    data = bytearray(binary.read_bytes())
    header, pos, va, _ = alias["interp"](data)
    symbols = {fields[-1]:int(fields[0],16) for l in package.run("nm","-n",binary).stdout.splitlines()
               if len(fields := l.split()) == 3}
    assert symbols[b"original_slack"] == va+section_byte
    struct.pack_into("<QQ",data,header+16,symbols[b"duplicate"],symbols[b"duplicate"])
    _, sections = rows(data)
    sym = next(s for _,s in sections if s[1] == 2)
    names = sections[sym[6]][1][4]
    at = next(i for i in range(sym[4],sym[4]+sym[5],sym[9])
              if data.startswith(b"original_slack\0",names+struct.unpack_from("<I",data,i)[0]))
    assert struct.unpack_from("<H",data,at+6) == (0xfff1,)
    for marked in (False,True):
        data[at+4] = 0x11 if marked else 0x10  # global STT_OBJECT versus STT_NOTYPE
        struct.pack_into("<Q",data,at+16,int(marked))
        source = work/("marked" if marked else "unmarked")
        source.write_bytes(data)
        yield marked, source, data[pos+section_byte]


def wire(path):
    return os.fsencode(path)+b"\0"


def observer(work, old, new):
    def observe(file, name, provider, slack, width, search=None, missing=False):
        data = file.read_bytes()
        _,pos,va,size = alias["interp"](data)
        ph = next(p for _,p in rows(data)[0] if p[0]==1 and p[3]<=va<p[3]+p[5])
        mapped = ph[2]+va-ph[3]
        assert size==width and data[pos+size-1]==0 and data[pos:pos+size].split(b"\0",1)[0] == os.fsencode(name)
        assert alias["named_interp"](data)[1] == wire(name) and data[mapped:mapped+len(wire(name))] == wire(name)
        assert os.fsencode(name) in package.run("readelf","-p",".interp",file).stdout
        if file in (work/"marked", work/"unmarked"):
            assert mapped != pos
        elif name == new and file == work/"short-trial":
            assert mapped == pos
        for mode in ({},{"LD_BIND_NOW":"1"}):
            env = package.ENV | mode | ({"LD_LIBRARY_PATH":str(search)} if search else {})
            file.chmod(0o755)
            assert not old.exists() and not new.exists()
            name.symlink_to("/lib/ld-linux-aarch64.so.1")
            try:
                run = subprocess.run([file,old,new,name],cwd="/",env=env,capture_output=True)
            finally:
                name.unlink(missing_ok=True)
            if missing:
                assert run.returncode==127 and provider.name.encode() in run.stderr
            else:
                assert run.returncode==0 and not run.stderr, (file,run.stderr)
                z, lib, seen = run.stdout.decode().splitlines()
                ver,path = lib.split(" ",1)
                assert Path(z).samefile(package.ZLIB) and ver=="1.3.2" and Path(path).samefile(provider)
                assert tuple(map(int,seen.split())) == (int(name==old),int(name==new),slack,width)
    return observe


def replay(work, trial, selected, broader):
    old,new = work/"original-long-interpreter",work/"B"
    observe = observer(work,old,new)
    lib = work/"build"
    old_width,new_width = len(wire(old)),len(wire(new))
    for marked,src,slack in sources(work,old,new):
        observe(src,old,lib/package.OLD,slack,old_width,lib)
        for tool,width,seen in [(trial,old_width,slack),(broader,new_width,slack if marked else 0)]:
            short = work/("short-trial" if tool==trial else "short-broader")
            package.run(tool,"--set-interpreter",new,"--output",short,src)
            assert package.run(tool,"--print-interpreter",short).stdout == os.fsencode(new)+b"\n"
            observe(short,new,lib/package.OLD,seen,width,lib)
    old.symlink_to("/lib/ld-linux-aarch64.so.1")
    try:
        try:
            subprocess.run([work/"short-trial"],cwd="/",env=package.ENV,capture_output=True)
        except FileNotFoundError:
            pass
        else:
            raise AssertionError("Execution succeeded without the requested interpreter")
    finally:
        old.unlink()
    pkg = work/"package"
    (pkg/"p").mkdir(parents=True)
    shutil.copy2(lib/package.OLD,pkg/"p")
    for tool,label in [(selected,"selected"),(broader,"broader")]:
        package.run(tool,"--set-rpath",package.RUNPATH,"--output",pkg/label,work/"short-trial")
    pkg = pkg.rename(work/"relocated")
    for tool,label in [(selected,"selected"),(broader,"broader")]:
        program,other = pkg/label,pkg/(label+"-replaced")
        observe(program,new,pkg/"p"/package.OLD,slack,old_width)
        package.run(tool,"--replace-needed",package.OLD,package.NEW,"--output",other,program)
        assert package.tags(other)[0] == [package.NEW.encode() if n==package.OLD.encode() else n for n in package.tags(src)[0]]
        assert package.path(other)==package.path(program)==[package.RUNPATH.encode()]
        assert package.run(tool,"--print-rpath",other).stdout == package.RUNPATH.encode()+b"\n"
        assert package.run(tool,"--print-needed",other).stdout.splitlines() == package.tags(other)[0]
        provider = pkg/"p"/package.NEW
        observe(other,new,provider,slack,old_width,missing=True)
        shutil.copy2(lib/package.NEW,provider)
        observe(other,new,provider,slack,old_width)
        provider.unlink()
        observe(other,new,provider,slack,old_width,missing=True)
        print(label,program.stat().st_size,other.stat().st_size,slack,old_width,new_width)
    first,reverse = pkg/"path-first",pkg/"then-interpreter"
    package.run(selected,"--set-rpath",package.RUNPATH,"--output",first,src)
    observe(first,old,pkg/"p"/package.OLD,slack,old_width)
    package.run(trial,"--set-interpreter",new,"--output",reverse,first)
    observe(reverse,new,pkg/"p"/package.OLD,slack,old_width)
    for tool,ok in [(trial,False),(broader,True)]:
        for setters in [("--set-interpreter",new,"--set-rpath",package.RUNPATH),
                        ("--set-rpath",package.RUNPATH,"--set-interpreter",new)]:
            mixed = pkg/"mixed"
            mixed.write_bytes(b"previous")
            proc = subprocess.run([tool,"--print-interpreter","--print-rpath",*setters,"--output",mixed,src],capture_output=True)
            assert proc.returncode == int(not ok)
            assert proc.stdout == os.fsencode(old)+(b"\n\n" if ok else b"\n")
            if ok:
                observe(mixed,new,pkg/"p"/package.OLD,slack,new_width)
            else:
                assert b"combined dynamic edit has no retained program-header derivation" in proc.stderr
                assert mixed.read_bytes()==b"previous"


def restore_terminal(original, supplied, output):
    """Transport only the section-name table, retaining its original bytes and both LOADs."""
    data = bytearray(supplied.read_bytes())
    programs, sections = rows(data)
    rx = next(p for _,p in programs if p[0] == 1 and p[1] == 5)
    dynamic = next(p for _,p in programs if p[0] == 2)
    assert rx[2]+rx[5] == len(data)
    new_slot = next(i+8 for i in range(dynamic[2],dynamic[2]+dynamic[5],16)
                    if struct.unpack_from("<Q",data,i)[0] == 5)
    assert rx[2] <= new_slot and new_slot+8 <= rx[2]+rx[5]
    assert rx[3]+new_slot-rx[2] != dynamic[3]+new_slot-dynamic[2]
    original_sections = rows(original.read_bytes())[1]
    labels = struct.unpack_from("<H",data,62)[0]
    base,row = sections[labels]
    assert row == original_sections[labels][1] and original_sections[labels] == max(original_sections,key=lambda x:x[1][4])
    _,last = max(sections,key=lambda x:x[1][4])
    assert last[2]&2 and data[row[4]+last[0]:].startswith(b".interp\0")
    assert row[1] == 3 and not row[2]&2 and row[3] == 0 and len(data)%max(1,row[8]) == 0
    payload = data[row[4]:row[4]+row[5]]
    struct.pack_into("<Q",data,base+24,len(data))
    output.write_bytes(data+payload)


def long_replay(work, trial, selected, broader, lean):
    old,short,new = work/"original-long-interpreter",work/"B",work/("i"*104)
    observe = observer(work,old,new)
    lib = work/"build"
    dest = work/"attempt"

    def refuses(src, args, stdout=b"", tool=trial):
        dest.write_bytes(b"previous")
        result = subprocess.run([tool,*args,"--output",dest,src],env=package.ENV,capture_output=True)
        assert result.returncode == 1 and result.stdout == stdout and dest.read_bytes() == b"previous"

    path = ["--set-rpath",package.RUNPATH]

    def relocate(tool, label, src, changed, slack):
        pkg = work/("package-"+label)
        (pkg/"p").mkdir(parents=True)
        shutil.copy2(lib/package.OLD,pkg/"p")
        if package.path(changed) == [package.RUNPATH.encode()]:
            shutil.copy2(changed,pkg/"run")
        else:
            package.run(tool,*path,"--output",pkg/"run",changed)
        pkg = pkg.rename(work/("relocated-"+label))
        first,renamed = pkg/"run",pkg/"renamed"
        observe(first,new,pkg/"p"/package.OLD,slack,len(wire(new)))
        rename = ["--replace-needed",package.OLD,package.NEW]
        package.run(tool,*rename,"--output",renamed,first)
        printed = package.run(tool,"--print-needed",*rename,"--output",dest,first)
        assert printed.stdout.splitlines() == package.tags(first)[0] and dest.read_bytes() == renamed.read_bytes()
        assert package.tags(renamed)[0] == [package.NEW.encode() if n==package.OLD.encode() else n for n in package.tags(src)[0]]
        assert package.path(renamed) == package.path(first) == [package.RUNPATH.encode()]
        provider = pkg/"p"/package.NEW
        observe(renamed,new,provider,slack,len(wire(new)),missing=True)
        shutil.copy2(lib/package.NEW,provider)
        old_provider = pkg/"p"/package.OLD
        old_provider.rename(pkg/"withdrawn-old")
        observe(first,new,old_provider,slack,len(wire(new)),missing=True)
        observe(renamed,new,provider,slack,len(wire(new)))
        (pkg/"withdrawn-old").rename(old_provider)
        provider.unlink()
        observe(first,new,old_provider,slack,len(wire(new)))
        observe(renamed,new,provider,slack,len(wire(new)),missing=True)
        print(label,"original, long, relocated and renamed sizes",*[p.stat().st_size for p in (src,changed,first,renamed)])

    for marked,src,slack in sources(work,old,short):
        observe(src,old,lib/package.OLD,slack,len(wire(old)),lib)
        refuses(src,["--set-interpreter",new])
        refuses(src,["--print-interpreter","--set-interpreter",new],os.fsencode(old)+b"\n")
        if not marked:
            continue
        changed = work/"long"
        args = ["--set-interpreter",new]
        package.run(broader,*args,"--output",changed,src)
        assert package.run(broader,"--print-interpreter",*args,"--output",dest,src).stdout == os.fsencode(old)+b"\n"
        assert changed.read_bytes() == dest.read_bytes()
        package.run(broader,*args,"--output",dest,changed)
        assert changed.read_bytes() == dest.read_bytes()
        observe(changed,new,lib/package.OLD,slack,len(wire(new)),lib)
        try:
            subprocess.run([changed,old,new,new],cwd="/",env=package.ENV,capture_output=True)
        except FileNotFoundError:
            pass
        else:
            raise AssertionError("kernel opened the withdrawn interpreter")
        refuses(changed,path)
        path_first = work/"path-first"
        package.run(selected,*path,"--output",path_first,src)
        refuses(path_first,args)
        refuses(path_first,["--print-interpreter",*args],os.fsencode(old)+b"\n")
        for order in (args+path,path+args):
            refuses(src,order)
            refuses(src,["--print-interpreter","--print-rpath",*order],os.fsencode(old)+b"\n")
        relocate(broader,"broader",src,changed,slack)
        path_then_interp = work/"public-path-then-interp"
        package.run(broader,*args,"--output",path_then_interp,path_first)
        reply = package.run(broader,"--print-interpreter",*args,"--output",dest,path_first)
        assert reply.stdout == os.fsencode(old)+b"\n" and dest.read_bytes() == path_then_interp.read_bytes()
        relocate(trial,"path-first-broader-interpreter",path_first,path_then_interp,slack)
        if lean:
            for original in (src,path_first):
                supplied = work/"supplied"
                subprocess.run([lean,"-DwarningAsError=true","--run",HERE/"ExtendedInterpreterSource.lean",
                                original,new,supplied],check=True)
                assert supplied.stat().st_size == original.stat().st_size+len(wire(new))
                observe(supplied,new,lib/package.OLD,slack,len(wire(new)),lib)
                package.run(trial,*args,"--output",dest,supplied)
                assert dest.read_bytes() == supplied.read_bytes()
                if original == src:
                    refuses(supplied,path)
                    refuses(supplied,path,tool=broader)
                    terminal = work/"terminal-after-interpreter"
                    restore_terminal(original,supplied,terminal)
                    observe(terminal,new,lib/package.OLD,slack,len(wire(new)),lib)
                    refuses(terminal,path,tool=selected)
                else:
                    relocate(trial,"supplied",original,supplied,slack)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("trial",type=Path)
    p.add_argument("--selected",type=Path,default=package.COMMAND)
    p.add_argument("--broader",type=Path,default=ROOT/"editor/.lake/build/bin/patchelf")
    p.add_argument("--long",action="store_true",help="compare the extension trial on a longer loader")
    p.add_argument("--source-lean",type=Path,help="also exercise the supplied file suffix on the long request")
    args=p.parse_args()
    with TemporaryDirectory(prefix="elf-interp-consumer.") as tmp:
        if args.long:
            long_replay(Path(tmp),args.trial.resolve(),args.selected.resolve(),args.broader.resolve(),args.source_lean)
        else:
            replay(Path(tmp),args.trial.resolve(),args.selected.resolve(),args.broader.resolve())
