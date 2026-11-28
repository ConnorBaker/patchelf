"""Run the registered loader name, ordinary path and byte subscribers on one mixed argv."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE/"dynamic-interpreter-wire.py"))
package, rows, interp = base["package"], base["rows"], base["interp"]
VENDOR, RELRO = 0x60000042, 0x6474e552

PROBE = """#include <elf.h>
#include <stdio.h>
#include <sys/auxv.h>
__attribute__((constructor)) static void read_segment(void) {
    const Elf64_Phdr *p = (void *)getauxval(AT_PHDR);
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i)
        if ((p[i].p_type == 0x60000042 || p[i].p_type == PT_GNU_RELRO) && p[i].p_memsz == 1) {
            FILE *maps = fopen("/proc/self/maps","r");
            char line[512], mode[5];
            unsigned long lo, hi;
            while (maps && fgets(line,sizeof line,maps))
                if (sscanf(line,"%lx-%lx %4s",&lo,&hi,mode)==3 && lo<=p[i].p_vaddr && p[i].p_vaddr<hi) {
                    fprintf(stderr, "%s %lx %u\\n", mode, p[i].p_vaddr, *(volatile unsigned char *)p[i].p_vaddr);
                    break;
                }
            if (maps) fclose(maps);
        }
}
"""


def replay(work, tool, check_repeat):
    src,old,slack,dyn,cell = base["source"](work)
    raw = src.read_bytes()
    _,nominal,addr,width = interp(raw)
    assert cell==dyn[2]+addr-dyn[3]
    name = raw[cell:raw.index(0,cell)]
    original = os.fsencode(old)
    lib = work/"p"
    lib.mkdir()
    shutil.copy2(work/"build"/package.OLD, lib)
    so = work/"probe.so"
    subprocess.run(["cc","-shared","-fPIC","-x","c","-","-o",so],input=PROBE.encode(),check=True)
    ph, sections = rows(raw)
    vendor_row = next(i for i,p in ph if p[0] == 0x6474e550)
    sym = next(s for _,s in sections if s[1] == 2)
    names = sections[sym[6]][1][4]
    at = next(i for i in range(sym[4], sym[4]+sym[5], sym[9])
              if raw.startswith(b"_edata\0", names+struct.unpack_from("<I",raw,i)[0]))
    assert raw[at+4]&15 == 0
    header, path = ["--set-interpreter",name,"--set-execstack"], ["--set-rpath",package.RUNPATH]
    prints = ["--print-interpreter","--print-rpath"]
    def edit(source, flags, out):
        return subprocess.run([tool,*flags,"--output",out,source],capture_output=True)
    def observe(file,kernel,provider,changed,*,search=False,missing=False,watch=None):
        file.chmod(0o755)
        for eager in ({},{"LD_BIND_NOW":"1"}):
            link = os.path.join(os.fsencode(work),kernel)
            os.symlink(b"/lib/ld-linux-aarch64.so.1",link)
            try:
                env = package.ENV|eager|({"LD_LIBRARY_PATH":str(work/"build")} if search else {})
                p = subprocess.run([file,name,changed,kernel],cwd=work,env=env|{"LD_PRELOAD":str(so)},capture_output=True)
            finally:
                if os.path.lexists(link): os.unlink(link)
            if missing:
                assert p.returncode==127 and provider.name.encode() in p.stderr
            else:
                assert p.returncode==0 and p.stderr==(b"" if watch is None else ("rw-p %x %d\n" % watch).encode()),p.stderr
                z,call,live=p.stdout.decode().splitlines()
                ver,filename=call.split(" ",1)
                assert Path(z).samefile(package.ZLIB) and ver=="1.3.2" and Path(filename).samefile(provider)
                assert tuple(map(int,live.split()))==(1,0,slack,width)

    assert len(package.RUNPATH.encode()) == len(package.RUNPATH)
    # Each case chooses a segment, an independent one-byte static object and its offset.
    cases = [(None,False,0,True), (None,True,0,False), (None,True,1,False), (None,True,2,True),
             (VENDOR,False,0,False), (VENDOR,False,2,True), (RELRO,False,0,True),
             (RELRO,True,0,False), (RELRO,False,2,True)]
    for kind,object_reader,delta,ok in cases:
        data=bytearray(raw)
        if object_reader:
            struct.pack_into("<BBHQQ",data,at+4,0x11,0,0xfff1,addr+delta,1)
        if kind is not None:
            struct.pack_into("<IIQQQQQQ",data,vendor_row,kind,4,cell+delta,addr+delta,addr+delta,1,1,1)
        src,out=work/"input",work/"out"
        src.write_bytes(data)
        baseline=None
        for flags in (header+path,path+header):
            for display in ([],prints):
                out.write_bytes(b"previous")
                result=edit(src,display+flags,out)
                assert result.stdout==(original+b"\n\n" if display else b"")
                assert result.returncode==int(not ok),result.stderr
                if not ok:
                    assert out.read_bytes()==b"previous"
                elif baseline is None:
                    baseline=out.read_bytes()
                else:
                    assert out.read_bytes()==baseline
        if kind is None and not object_reader:
            plain=work/"plain"
            shutil.copy2(out,plain)
            changed=bytes(baseline[cell:baseline.index(0,cell)])
            assert changed!=name and int.from_bytes(baseline[cell:cell+8],"little")==int.from_bytes(raw[cell:cell+8],"little")+len(package.RUNPATH)+1
        watch=lambda b: (addr+delta,b[cell+delta]) if kind in (VENDOR,RELRO) else None
        observe(src,original,work/"build"/package.OLD,changed,search=True,watch=watch(data))
        if ok:
            _,offset,va,n=interp(baseline)
            assert va!=addr and offset==nominal and n==width and baseline[nominal+n-1]==0
            assert [p[1]&1 for _,p in rows(baseline)[0] if p[0]==0x6474e551]==[1]
            assert base["shared"]["alias"]["named_interp"](baseline)[1]==name+b"\0"
            assert package.path(out)==[package.RUNPATH.encode()] and package.tags(out)[0]==package.tags(src)[0]
            assert (data[cell+delta]!=baseline[cell+delta])==(delta!=2)
            observe(out,name,lib/package.OLD,changed,watch=watch(baseline))

    passive = package.run(tool,"--print-interpreter","--print-rpath","--print-execstack","--print-needed",plain)
    assert passive.stdout==name+b"\n"+package.RUNPATH.encode()+b"\nexecstack: X\n"+b"".join(n+b"\n" for n in package.tags(plain)[0])
    if check_repeat:
        again = work/"again"
        result = edit(plain,prints+header+path,again)
        assert result.returncode==0 and result.stdout==name+b"\n"+package.RUNPATH.encode()+b"\n"
        assert again.read_bytes()==plain.read_bytes()
    renamed=work/"renamed"
    result=edit(plain,["--print-needed","--replace-needed",package.OLD,package.NEW],renamed)
    assert result.returncode==0 and result.stdout.splitlines()==package.tags(plain)[0]
    assert package.tags(renamed)[0]==[package.NEW.encode() if n==package.OLD.encode() else n for n in package.tags(plain)[0]]
    assert package.path(renamed)==package.path(plain)
    provider=lib/package.NEW
    observe(renamed,name,provider,changed,missing=True)
    shutil.copy2(work/"build"/package.NEW,provider)
    observe(renamed,name,provider,changed)
    provider.unlink()
    observe(renamed,name,provider,changed,missing=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tool",type=lambda p:Path(p).resolve())
    cli.add_argument("--check-repeat",action="store_true")
    args=cli.parse_args()
    with TemporaryDirectory(prefix="elf-joint-review.") as tmp:
        replay(Path(tmp),args.tool,args.check_repeat)
