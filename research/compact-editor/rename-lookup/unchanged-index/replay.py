"""Check the original GNU/SysV lookup law and run a package with two symbol versions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes
import os
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EDITOR = ROOT/"editor"
BROAD = EDITOR/".lake/build/bin/patchelf"
SELECTED = ROOT/"theory/.lake/build/bin/patchelf-theory"
LIB = "libprovider-vBA"


def run(*argv, **options):
    return subprocess.run(argv,capture_output=True,**options)


def build(directory, kind, default="vAb"):
    directory.mkdir()
    versions = directory/"versions"
    versions.write_text("V1 {global: vAb;}; V2 {global: "+default+"; spare_zzzz; extra_*; local: *;} V1;\n")
    padding = "\n".join(f"int extra_{i}(void) {{ return {i}; }}" for i in range(38))
    common = ["cc","-fPIC","-shared","-nostdlib","-Wl,--hash-style="+kind]
    run(*common,"-Wl,-soname,"+LIB,"-Wl,--version-script="+str(versions),"-o",directory/LIB,"-x","c","-",
        input=('''int old(void){return 11;} int next(void){return 22;} int spare_zzzz(void){return 0;}
__asm__(".symver old,vAb@V1"); __asm__(".symver next,DEFAULT@@V2");\n'''.replace('DEFAULT',default)+padding).encode(),check=True)
    run(*common,"-Wl,-rpath,$ORIGIN","-Wl,--no-as-needed","-L"+str(directory),"-l:"+LIB,"-o",directory/"client.so",
        "-x","c","-",input='''extern int DEFAULT(void), explicit_v1(void); __asm__(".symver explicit_v1,vAb@V1");
int read_both(void){return 100*DEFAULT()+explicit_v1();} int spare_zzzz(void){return 0;}'''.replace('DEFAULT',default).encode(),check=True)


def client(directory, name="client.so", eager=False):
    env = {k:v for k,v in os.environ.items() if k not in ("LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT")}
    if eager:
        env["LD_BIND_NOW"] = "1"
    return run(directory.parent/"guest",directory/name,env=env)


def check_direct(src, target, out):
    return run("lake","env","lean","-DwarningAsError=true","--run",HERE/"ResidentLookup.lean",src,target,out,cwd=EDITOR)


SH = struct.Struct("<IIQQQQIIQQ")
SYM = struct.Struct("<IBBHQQ")


def raw_symbol(src):
    raw = src.read_bytes()
    s = struct.unpack_from("<Q",raw,40)[0]
    ss = [SH.unpack_from(raw,s+i*SH.size) for i in range(struct.unpack_from("<H",raw,60)[0])]
    dyn = next(r for r in ss if r[1] == 11)
    def records(section):
        return [(p,SYM.unpack_from(raw,p)) for p in range(section[4],section[4]+section[5],section[9])]
    pool = ss[dyn[6]][4]
    occurrences = [(p,r) for p,r in records(dyn) if raw.startswith(b"vAb\0",pool+r[0])]
    (p,row),(q,other) = occurrences
    if src.parent.name == "gnu":
        gnu = next(s for s in ss if s[1] == 0x6ffffff6)
        first, = struct.unpack_from("<I",raw,gnu[4]+4)
        assert all(((at-dyn[4])//dyn[9] < first) == (src.name == "client.so") for at,_ in occurrences)
    assert row[0] == other[0]
    vers = next(s for s in ss if s[1] == 0x6fffffff)
    version_words = [vers[4]+2*((a-dyn[4])//dyn[9]) for a in (p,q)]
    sym = next(r for r in ss if r[1] == 2)
    locals_ = [n for n,r in records(sym) if r[1] == 4 or
               (r[1] == 0 and r[3] and raw[ss[sym[6]][4]+r[0]:].startswith(b"$"))]
    return (ss.index(dyn),p+dyn[3]-dyn[4]),(dyn[6],ss[dyn[6]][3]+row[0]),locals_,version_words


def native_lookup(src, name, va, original_name):
    lib = ctypes.CDLL(str(src))
    loader = ctypes.CDLL(None)
    loader.dlvsym.argtypes = [ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p]
    loader.dlvsym.restype = ctypes.c_void_p
    loader.dlinfo.argtypes = [ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p]
    link = ctypes.POINTER(ctypes.c_void_p)()
    assert loader.dlinfo(lib._handle,2,ctypes.byref(link)) == 0
    def version(v):
        addr = loader.dlvsym(lib._handle,name.encode(),v)
        assert addr
        return ctypes.CFUNCTYPE(ctypes.c_int)(addr)()
    return (getattr(lib,name)(),version(b"V1"),version(b"V2"),ctypes.c_uint32.from_address(link[0]+va).value,ctypes.string_at(link[0]+original_name,4))


def merged_versions(work, mapping):
    src, out, stub = (work/k for k in ("merge-source","merge-target","unversioned-stub"))
    build(src,"gnu",default="vBA")
    out.mkdir()
    stub.mkdir()
    mapping.write_text("vAb vBA\n")
    for file in (LIB,"client.so"):
        public = run(BROAD,"--rename-dynamic-symbols",mapping,"--output",work/("ordinary-"+file),src/file)
        if file == LIB:
            assert public.returncode != 0 and b"distinct symbol definitions" in public.stderr
        else:
            assert public.returncode == 0, public.stderr
        check = check_direct(src/file,"vBA",out/file)
        assert check.returncode == 0 and b"original qualifier true, public observation true" in check.stdout, check.stderr
    run("cc","-shared","-nostdlib","-fPIC","-Wl,-soname,"+LIB,"-x","c","-","-o",stub/LIB,
        input=b"int vBA(void){return 0;} int vAb(void){return 0;}",check=True)
    for name in ("vAb","vBA"):
        proxy = "unversioned-"+name
        run("cc","-shared","-nostdlib","-fPIC","-Wl,-rpath,$ORIGIN","-Wl,--no-as-needed","-L"+str(stub),
            "-l:"+LIB,"-x","c","-","-o",src/proxy,input=("extern int "+name+
            "(void); int read_both(void){return "+name+"();}").encode(),check=True)
        assert b"No version information found" in run("readelf","-V",src/proxy,check=True).stdout
        assert b"JUMP_SLOT" in run("readelf","-Wr",src/proxy,check=True).stdout
    (out/"unversioned-vBA").write_bytes((src/"unversioned-vBA").read_bytes())
    for eager in (False,True):
        assert client(src,eager=eager).stdout == client(out,eager=eager).stdout == b"2211\n"
        assert client(src,"unversioned-vAb",eager).stdout == client(out,"unversioned-vBA",eager).stdout == b"11\n"
        assert client(src,"unversioned-vBA",eager).stdout == b"22\n"
    loader = ctypes.CDLL(None)
    loader.dlvsym.argtypes = [ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p]
    loader.dlvsym.restype = ctypes.c_void_p
    for file,expected in ((src/LIB,[None,22]),(out/LIB,[11,22])):
        provider = ctypes.CDLL(str(file))
        assert provider.vBA() == 22
        addresses = [loader.dlvsym(provider._handle,b"vBA",v) for v in (b"V1",b"V2")]
        assert [ctypes.CFUNCTYPE(ctypes.c_int)(p)() if p else None for p in addresses] == expected
    print("Two explicit relocations 2211 -> 2211, dlsym(vBA) 22 -> 22, unversioned JUMP_SLOT(vBA) 22 -> 11")


def build_guest(work):
    run("cc","-x","c","-","-o",work/"guest","-ldl",input=b"""#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    void *h = dlopen(argv[1], RTLD_LAZY);
    if (!h) { fprintf(stderr,"%s\\n",dlerror()); return 127; }
    int (*both)(void) = dlsym(h,"read_both");
    if (!both) return 126;
    printf("%d\\n",both()); return 0;
}""",check=True)


def run_all(work):
    build_guest(work)
    original_law = work/"OriginLaw.lean"
    original_law.write_bytes((EDITOR/"Editor/SymbolHash.lean").read_bytes() + (HERE/"GnuHash.lean.inc").read_bytes())
    run("lake","env","lean","-DwarningAsError=true",original_law,cwd=EDITOR,check=True)
    mapping = work/"map"
    merged_versions(work,mapping)
    for kind in ("gnu","sysv","both"):
        src = work/kind
        build(src,kind)
        assert client(src).stdout == b"2211\n"
        for new in ("vBA","zzzz"):
            candidate, broad = work/(kind+"-"+new),work/(kind+"-"+new+"-broad")
            candidate.mkdir(); broad.mkdir()
            mapping.write_text("vAb "+new+"\n")
            for f in ("client.so",LIB):
                direct = check_direct(src/f,new,candidate/f)
                assert direct.returncode == 0, direct.stderr
                expected = (kind == "gnu" and (f == "client.so" or new == "vBA")) or (
                    kind in ("sysv","both") and f == "client.so" and new == "zzzz")
                assert ("original qualifier "+str(expected).lower()).encode() in direct.stdout, direct.stdout
                assert ("public observation "+str(expected).lower()).encode() in direct.stdout, direct.stdout
                print(direct.stdout.decode().strip())
                run(BROAD,"--rename-dynamic-symbols",mapping,"--output",broad/f,src/f,check=True)
                assert ((candidate/f).read_bytes() == (broad/f).read_bytes()) == expected
            c = client(candidate)
            assert ((c.stdout == b"2211\n") if new == "vBA" and kind in ("gnu","both")
                    else c.returncode != 0 and b"undefined symbol" in c.stderr)
            assert client(broad).stdout == b"2211\n"
    src = work/"gnu"/LIB
    raw_symbol(work/"gnu/client.so")
    (sym,va),(strings,spelling),records,version_words = raw_symbol(src)
    lookup = lambda file,name: native_lookup(file,name,va,spelling)
    old,changed = lookup(src,"vAb"),lookup(work/"gnu-vBA"/LIB,"vBA")
    assert old[:3] == changed[:3] == (22,11,22) and old[3] != changed[3] and old[4] == changed[4] == b"vAb\0"
    print(f"Default / V1 / V2, st_name at {va:#x}, spelling at {spelling:#x}: {old} -> {changed}")
    mapping.write_text("vAb vBA\n")
    def family(source,output):
        return run("lake","env","lean","-DwarningAsError=true","--run",HERE/"OccurrenceRename.lean",source,output,cwd=ROOT/"theory")
    for label,grants in (("low",[(sym,va,1)]),("high",[(sym,va+3,1)]),("string",[(strings,spelling,4)]),
                         ("conflict",[(sym,va,1),(strings,spelling,4)])):
        data = bytearray(src.read_bytes())
        for record,(section,addr,size) in zip(records,grants):
            struct.pack_into("<BBHQQ",data,record+4,1,0,section,addr,size)
        marked = work/(label+"-marked")
        marked.write_bytes(data)
        assert lookup(marked,"vAb") == old
        for writer in ("direct","broad","family"):
            out = work/(label+"-"+writer)
            edit = (family(marked,out) if writer == "family" else check_direct(marked,"vBA",out) if writer == "direct"
                    else run(BROAD,"--rename-dynamic-symbols",mapping,"--output",out,marked))
            assert (edit.returncode == 0) == (label != "conflict" and (label != "low" or writer == "family")), edit.stderr
            if edit.returncode == 0:
                observed = lookup(out,"vBA")
                assert observed[:3] == old[:3]
                if label in ("low","string"):
                    assert observed[3:] == ((old[3],b"vBA\0") if label == "low" else (changed[3],b"vAb\0"))
    client_src = work/"gnu/client.so"
    for label in ("low","string"):
        relocated = work/("relocated-"+label)
        relocated.mkdir()
        assert family(client_src,relocated/"client.so").returncode == 0
        (relocated/LIB).write_bytes((work/(label+"-family")).read_bytes())
        for eager in (False,True):
            assert client(relocated,eager=eager).stdout == b"2211\n"
    relocated = work/"relocated-low"
    # Only the version associated with each ordinal changes. Both names, actual
    # hash bytes, retained st_name, descriptors and machine code remain fixed.
    file = relocated/LIB
    intended = file.read_bytes()
    swapped = bytearray(intended)
    a,b = version_words
    swapped[a:a+2],swapped[b:b+2] = swapped[b:b+2],swapped[a:a+2]
    wrong = work/"swapped-provider"
    wrong.write_bytes(swapped)
    assert lookup(wrong,"vBA")[:3] == (11,22,11)
    file.write_bytes(swapped)
    assert client(relocated).stdout == b"1122\n"
    file.write_bytes(intended)
    run(SELECTED,"--set-rpath","$ORIGIN/p","--output",relocated/"path.so",relocated/"client.so",check=True)
    run(SELECTED,"--replace-needed",LIB,"vBA","--output",relocated/"renamed.so",relocated/"path.so",check=True)
    (relocated/"p").mkdir()
    file.rename(relocated/"p/vBA")
    for eager in (False,True):
        assert client(relocated,"renamed.so",eager).stdout == b"2211\n"
    (relocated/"p/vBA").rename(relocated/"withdrawn")
    assert client(relocated,"renamed.so").returncode != 0
    assert run(SELECTED,"--rename-dynamic-symbols",mapping,"--output",work/"missing",src).returncode == 1


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-resident-version-") as d:
        run_all(Path(d))
