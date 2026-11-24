"""Store-backed first-cache publication and its actual ELF readers on AArch64."""
from pathlib import Path
import hashlib
import os
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SHARED = HERE.parents[1] / "section-owners"
STRUCTURE = runpy.run_path(str(SHARED / "replay.py"))
sections, rows = STRUCTURE["named"], STRUCTURE["rows"]
CACHE = b".note.nixos.ldcache"
GNU = b".note.gnu.property"
NIX = Path("/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib")
HELLO = Path("/nix/store/hwrycgha80xa6n743pfqa3s1wn4bakx7-hello-2.12.3/bin/hello")

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def command(*argv, **kw):
    return subprocess.run(argv, capture_output=True, **kw)

def build(d, selected, candidate, cpp, zlib, hello):
    needed = "libz.so.1"
    lib = zlib / needed
    expected = needed.encode() + b"\0=" + os.fsencode(lib) + b"\0\0"
    run = lambda *args: command(*args, check=True).stdout
    for tool in (selected,candidate,cpp):
        print(tool.name,digest(tool))
    run("cc", HERE/"call.c", "-ldl", "-o", d/"call")
    run("cc", SHARED/"observe.c", "-ldl", "-o", d/"observe")
    obj = d/"request.c"
    obj.write_text("extern const char *zlibVersion(void);\n"
                   "const char *package_version(void) { return zlibVersion(); }\n"
                   "int package_status(void) { return zlibVersion()[0]; }\n"
                   "char declared_byte = 42;\n")
    bypass = d/"override"
    bypass.mkdir()
    (d/"override.c").write_text('const char *zlibVersion(void) { return "override"; }\n')
    run("cc","-nostdlib","-fPIC","-shared","-Wl,-soname,libz.so.1",d/"override.c","-o",bypass/needed)
    def observe(f):
        got=run(d/"call",f).split()
        assert got==[b"1.3.2",os.fsencode(lib)], got
        override=command(d/"call",f,env=dict(os.environ,LD_LIBRARY_PATH=str(bypass)),check=True).stdout.split()
        assert override==[b"override",os.fsencode(bypass/needed)]
        return run(d/"observe",f).splitlines()
    def form(f):
        b=f.read_bytes()
        hdr=dict(sections(b)).get(CACHE)
        if hdr is None: return None
        raw=b[hdr[4]:hdr[4]+hdr[5]]
        n,l,t=struct.unpack_from('<III',raw)
        assert n==6 and t==0x63a86cb6 and raw[12:18]==b'NixOS\0'
        return raw[20:20+l],raw
    def write(tool,src,dst):
        dst.write_bytes(b"untouched")
        act=command(tool,"--build-resolution-cache","--output",dst,src)
        assert not act.stdout
        if act.returncode: assert dst.read_bytes()==b"untouched"
        return act.returncode,act.stderr
    for name,id_mode in (("property","none"),("sibling","sha1")):
        source = d/(name+".so")
        run("cc","-shared","-nostdlib","-fPIC","-mbranch-protection=standard",
            "-Wl,--build-id="+id_mode+",-z,force-bti,--hash-style=both,-rpath,"+str(zlib),
            obj,lib,"-o",source)
        before = observe(source)
        oldnames=dict(sections(source.read_bytes()))
        phs=rows(source.read_bytes())
        props=[p for _,p in phs if p[0] in (4,0x6474e553)]
        assert len([p for p in props if p[7]==8])==2 and form(source) is None
        if name=="property": assert [p[7] for p in props if p[0]==4]==[8]
        outputs=[]
        for label,tool in (("old",selected),("fallback",candidate),("upstream",cpp)):
            out=d/(name+"-"+label)
            result=write(tool,source,out)
            if (name,label)==("property","old"):
                assert result==(1,b"patchelf: no extensible PT_NOTE\n")
                print(name,label,result[0],result[1].decode().strip())
                continue
            assert result==(0,b""),result
            desc,raw=form(out)
            assert desc==expected
            seen=observe(out)
            assert sum(row.startswith(b"segment 4 ") and row.endswith(raw.hex().encode()) for row in seen)==1
            if label=="fallback" and name=="property":
                g=oldnames[GNU]
                assert dict(sections(out.read_bytes()))[GNU][3:7]==g[3:7]
                assert all(row in seen for row in before if row.startswith(b"segment "))
            os.utime(out,ns=(1000000000,1000000000))
            orig=out.read_bytes()
            assert command(tool,"--build-resolution-cache",out,check=True).stderr==b""
            assert out.read_bytes()==orig and out.stat().st_mtime_ns==1000000000
            outputs.append(out)
            print(name,label,"header count",len(phs),len(rows(orig)),"stored descriptor",len(desc),
                  "original and built call Nix zlib 1.3.2; override selected; unchanged repeat")
        if name=="sibling": assert outputs[0].read_bytes()==outputs[1].read_bytes()
        if name=="property":
            for label,tool in (("fallback",candidate),("upstream",cpp)):
                out=d/("edited-"+label)
                command(tool,"--set-rpath",str(bypass),"--output",out,outputs[0],check=True)
                assert form(out) is None
                assert run(d/"call",out).split()==[b"override",os.fsencode(bypass/needed)]
            # Enrol the low or high byte of e_phnum using the same exported
            # byte symbol. Resolve it again in a fresh mapped process.
            for address in (56,57):
                enrolled=bytearray(source.read_bytes())
                sh=STRUCTURE["cache"].sections(enrolled)[2]
                for tab in (t for t in sh if t[1] in (2,11)):
                    strings=sh[tab[6]][4]
                    cell,=[i for i in range(tab[4],tab[4]+tab[5],tab[9]) if enrolled.startswith(
                        b"declared_byte\0",strings+struct.unpack_from("<I",enrolled,i)[0])]
                    struct.pack_into("<Q",enrolled,cell+8,address)
                inp=d/("subscription"+str(address)+".so"); inp.write_bytes(enrolled)
                before_count=run(d/"call",inp,"declared")
                assert int(before_count)==(len(phs) if address==56 else 0)
                out=d/"subscribed-out.so"
                built=write(candidate,inp,out)
                if address==56:
                    assert built==(1,b"patchelf: note placement changes observed storage\n"),built
                    assert write(cpp,inp,out)==(0,b"")
                    assert run(d/"call",out,"declared")!=before_count
                else:
                    assert built==(0,b"") and run(d/"call",out,"declared")==before_count
                    assert form(out)[0]==expected
                    observe(out)
                print("subscribed e_phnum byte",address,"original",int(before_count),"fallback",built)
            hdr,p=next((i,p) for i,p in phs if p[0]==4)
            for label,index,value in (("unmapped",16,0x40000000),("partial",40,p[5]-1)):
                wrong=bytearray(source.read_bytes())
                struct.pack_into("<Q",wrong,hdr+index,value)
                alt=d/(label+".so");alt.write_bytes(wrong)
                a=write(selected,alt,d/"control-old"); b=write(candidate,alt,d/"control-new")
                assert a==b and a[0]==1,(a,b)
                print(label,a[1].decode().strip())
    if hello:
        assert run(hello)==b"Hello, world!\n"
        out=d/"hello"
        assert write(selected,hello,out)==(0,b"")
        out.chmod(0o755); assert run(out)==run(hello)
        alt=d/"other-hello"
        assert write(candidate,hello,alt)==(0,b"") and out.read_bytes()==alt.read_bytes()
        assert all(p[0]!=0 for _,p in rows(hello.read_bytes()))
        post=dict(sections(out.read_bytes()))[CACHE]
        print("installed hello",digest(hello),len(hello.read_bytes()),len(out.read_bytes()),"headers",
              len(rows(hello.read_bytes())),len(rows(out.read_bytes())),"note starts",post[4])

if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp),*(Path(f).resolve() for f in sys.argv[1:4]),
              Path(sys.argv[4]) if len(sys.argv)>4 else NIX,HELLO)
