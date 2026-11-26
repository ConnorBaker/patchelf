"""Observe REMOVE in the loader, the original string table, and both cache readers."""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

from needed_version import upstream
from needed_wire import ENV, THEORY, run, tags
from path_policy import READERS, RPATH, RUNPATH, STORE_PATH, declared, package, roots
from replacement_command import COMMAND


def guest(file, search=None, *args):
    env = dict(ENV, LD_LIBRARY_PATH=search) if search else ENV
    p = subprocess.run([file,*args],cwd=file.parent,env=env,capture_output=True)
    if p.returncode==127:
        assert b"libmiddle-path.so" in p.stderr
    return p.returncode,p.stdout


def exercise(root, editor, cpp):
    root.mkdir()
    base = package(root)
    out = root/"out"
    def edit(src, *args, ok=True):
        before = src.read_bytes()
        out.write_bytes(b"previous publication")
        out.chmod(0o755)
        p = subprocess.run([editor,*args,"--output",out,src],env=ENV,capture_output=True)
        assert src.read_bytes()==before and (p.returncode==0)==ok, (src,args,p.stderr)
        if not ok:
            assert out.read_bytes()==b"previous publication"
        return p.stdout
    # REMOVE suppresses either setter after all of its arguments have been parsed.
    src = declared(base,[(RPATH,b"B"),(RUNPATH,b"A"),(RUNPATH,b"B")])
    original = roots(src.read_bytes())[2]
    assert edit(src,"--remove-rpath")==b""
    clean = out.read_bytes()
    assert roots(clean)[0]==[] and roots(clean)[2]==original and tags(src)[0]==tags(out)[0]
    needed = b"".join(n+b"\n" for n in tags(src)[0])
    for flag in ("--set-rpath","--add-rpath"):
        for choices in [["--remove-rpath",flag,"A"],[flag,"A","--remove-rpath"]]:
            assert edit(src,"--print-needed",*choices,"--print-rpath")==b"B\n"+needed
            assert out.read_bytes()==clean
        assert edit(src,"--print-rpath","--remove-rpath",flag,"@"+str(root/"absent"),ok=False)==b""
    assert edit(src,"--remove-rpath","--add-rpath","A","--set-rpath","B","--print-rpath",ok=False)==b""
    assert edit(base,"--remove-rpath","--print-rpath")==b"\n" and out.read_bytes()==base.read_bytes()

    # This path is the only ELF reference to the store hash; upstream REMOVE retains it.
    notes = runpy.run_path(str(THEORY.parent/"editor/tests/resolution_note.py"))["NOTES"]
    linked = root/"linked"
    path = b"A:"+STORE_PATH+b"/unused"
    run("cc","-fPIE","-pie","-fno-stack-protector",b"-Wl,--disable-new-dtags,-rpath,"+path,
        "-x","c","-","-L"+str(root/"A"),"-lmiddle-path","-Wl,-rpath-link,"+str(root/"A"),"-o",linked,
        input=(notes+'''
#include <stdlib.h>
extern int middle(void);
static int word(struct dl_phdr_info *o, size_t n, void *va) {
    if (*o->dlpi_name) return 0;
    printf("%u\\n",*(const uint32_t *)(o->dlpi_addr + *(uintptr_t *)va));
    return 1;
}
int main(int argc,char **argv) {
    if (argc==2) { uintptr_t va=strtoul(argv[1],NULL,0); dl_iterate_phdr(word,&va); }
    else dl_iterate_phdr(notes,"");
    return middle();
}
''').encode())
    store_hash = STORE_PATH.split(b"/")[3].split(b"-")[0]
    assert linked.read_bytes().count(store_hash)==1 and guest(linked)==(31,b"")
    assert edit(linked,"--print-rpath","--remove-rpath")==path+b"\n"
    assert out.read_bytes().count(store_hash)==1 and roots(out.read_bytes())[2]==roots(linked.read_bytes())[2]
    assert guest(out)==(127,b"") and guest(out,"B")== (80,b"")

    named = lambda file: b".note.nixos.ldcache" in run("readelf","-SW",file).stdout
    cached = root/"cached"
    run(cpp,"--build-resolution-cache","--output",cached,linked,cwd=root)
    for pathless in (False,True):
        subject = root/"subject"
        raw = bytearray(cached.read_bytes())
        if pathless:
            # The genuine cache remains in its original section and PT_NOTE. Turn off
            # the path so REMOVE has no path rows to delete, but must still drop the cache.
            _,fields,_ = roots(raw)
            cell, = [at-8 for tag,_,at in fields if tag==RPATH]
            struct.pack_into("<QQ",raw,cell,24,0)
        subject.write_bytes(raw)
        subject.chmod(0o755)
        status,mapped = guest(subject,"A")
        assert status==31 and named(subject) and mapped.startswith(b"cache ")
        assert edit(subject,"--print-rpath","--remove-rpath")== (b"\n" if pathless else path+b"\n")
        assert not named(out) and guest(out,"A")== (31,b"")
        assert roots(out.read_bytes())[0]==[] and roots(out.read_bytes())[2]==roots(raw)[2]

    # Pinned BUILD may leave __abi_tag at its old VA while moving .note.ABI-tag.
    # The original still passes above. Point the same symbol at the actual PT_NOTE
    # header being retired, so its file-backed cell would now change.
    raw = bytearray(cached.read_bytes())
    programs,sections = READERS["rows"](raw)
    cell, = [at for at,p in programs if p[0]==4 and raw[p[2]+12:p[2]+18]==b"NixOS\0"]
    load, = [p for _,p in programs if p[0]==1 and p[2]<=cell< p[2]+p[5]]
    address = load[3]+cell-load[2]
    assert guest(cached,"A",str(address)) == (31,b"4\n")
    assert edit(cached,"--remove-rpath") == b""
    status,word = guest(out,"A",str(address))
    assert status==31 and int(word)!=4
    for _,s in sections:
        if s[1]!=2: continue
        pool = sections[s[6]][1][4]
        for row in range(s[4],s[4]+s[5],24):
            idx,info,_,section,va,length = struct.unpack_from("<IBBHQQ",raw,row)
            if info!=1 or READERS["spelling"](raw,pool+idx)!=b"__abi_tag": continue
            assert va != address and length > 0
            for sec in (section,0xfff1):   # Original section-relative or SHN_ABS.
                struct.pack_into("<HQQ",raw,row+6,sec,address,length)
                cached.write_bytes(raw)
                assert guest(cached,"A")[1].startswith(b"cache ")
                assert edit(cached,"--print-rpath","--remove-rpath",ok=editor==cpp)==path+b"\n"
                if editor==cpp:
                    assert not named(out) and guest(out,"A")== (31,b"")
            return
    raise AssertionError("expected a GNU __abi_tag ELF object")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream",type=Path)
    parser.add_argument("--theory",type=Path,default=COMMAND)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="remove-rpath-") as tmp:
        root = Path(tmp)
        reference = args.upstream.resolve() if args.upstream else upstream(root)
        exercise(root/"reference",reference,reference)
        exercise(root/"theory",args.theory.resolve(),reference)
