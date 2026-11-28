"""Register a shortened loader with a separate, formerly active spelling in a private Nix store."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import runpy
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
directories = runpy.run_path(str(HERE/"named-interpreter.py"))["directories"]
research = HERE.parents[1]
registrar = runpy.run_path(str(research/"production-resolution-cache/residual-nix.py"))["registrar"]
rows = runpy.run_path(str(research/"denotation/tests/growth/needed-prefix.py"))["rows"]

GUEST = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <sys/auxv.h>
#include <unistd.h>
#include <stdlib.h>
__attribute__((used,section(".nominal"))) static const char nominal[]=OLD;
__attribute__((used,section(".registered"))) static const char registered[]=OLD;
int main(int argc, char **argv) {
    if (argc!=6 || unlink(argv[2])) return 1;
    void *h=dlopen(argv[1],RTLD_NOW|RTLD_NOLOAD);
    struct link_map *map;
    if (!h || dlinfo(h,RTLD_DI_LINKMAP,&map) || map->l_addr!=getauxval(AT_BASE)
        || dlopen(argv[3],RTLD_NOW|RTLD_NOLOAD)) return 2;
    size_t width=strtoul(argv[5],0,0);
    return write(1,(void*)strtoul(argv[4],0,0),width)!=(ssize_t)width;
}
"""


def exercise(work, command):
    provider, link = work/"provider", work/"A"
    provider.mkdir()
    (provider/"ld").symlink_to(link)
    key, register = registrar(work/"private",provider)
    old = work/"private/store"/(key.decode()+"-provider")/"ld"
    original = os.fsencode(old)
    index = original.index(key)
    new = work/("X"*(index+32-len(os.fsencode(work))-1))
    assert len(os.fsencode(new)) == index+32 < len(original)
    src = work/"src"
    subprocess.run(["cc","-fno-pie","-no-pie","-Os","-s","-Wl,--build-id=none",
                    "-Wl,--dynamic-linker="+str(old),"-DOLD="+json.dumps(str(old)),"-x","c","-","-ldl","-o",src],
                   input=GUEST.encode(),check=True)
    data = bytearray(src.read_bytes())
    (p,_), sections = directories(data)
    nominal_header, nominal = sections[b".nominal"]
    registered_header, registered = sections[b".registered"]
    named = sections[b".interp"][1]
    assert data.count(key)==3 and all(data[s[4]:s[4]+s[5]]==original+b"\0" for s in (nominal,named,registered))
    struct.pack_into("<3Q",data,p+8,nominal[4],registered[3],registered[3])
    for sh in (nominal_header,registered_header):
        struct.pack_into("<Q",data,sh+32,0)
    src.write_bytes(data)
    pos, va = registered[4]+index, registered[3]+index
    ps,ss = rows(data)
    assert not any(s[1]!=8 and s[4]<=pos<s[4]+s[5] for _,s in ss)
    assert not any(ph[0]!=1 and ph[2]<=pos<ph[2]+ph[5] for _,ph in ps)
    for _,s in ss:
        if s[1] in (2,11):
            for at in range(s[4],s[4]+s[5],s[9]):
                addr,width = struct.unpack_from("<QQ",data,at+8)
                assert data[at+4]%16!=1 or not addr<=va<addr+width
    out = work/"edited"
    subprocess.run([*command,src,new,out],check=True)
    out.chmod(0o755)
    fresh=out.read_bytes()
    (_,ph),sections = directories(fresh)
    named = sections[b".interp"][1]
    wire = os.fsencode(new)+b"\0"
    assert ph[2:4]==(nominal[4],nominal[3]) and fresh.count(key)==1 and fresh[pos:pos+32]==key
    assert fresh[named[4]:named[4]+named[5]]==wire and fresh[ph[2]:ph[2]+len(wire)]==wire
    assert fresh[ph[2]+ph[5]-1]==0 and not ph[2]<=pos<ph[2]+ph[5]
    assert os.fsencode(new) in subprocess.check_output(["readelf","-p",".interp",out])
    retired = work/"retired"
    image = bytearray(fresh)
    image[pos] = ord("X")  # One additional explicit grant at the old registered address.
    assert key not in image
    retired.write_bytes(image)
    retired.chmod(0o755)
    for file,active,full in [(src,old,key),(out,new,key),(retired,new,b"X"+key[1:])]:
        for width,needed in [(1,key[1:2]),(32,full)]:
            active_link,other = (link,new) if active==old else (new,old)
            assert not link.exists() and not new.exists()
            active_link.symlink_to("/lib/ld-linux-aarch64.so.1")
            assert subprocess.check_output([file,active,active_link,other,hex(va+int(width==1)),str(width)])==needed
        assert register(file) == (file!=retired)
    assert not register(out,admit=False)
    print("source/output/one-byte alternative",3,1,0,"registered True True False",
          "source/request widths",len(original)+1,len(wire),"last hash at",pos)


if __name__=="__main__":
    if len(sys.argv)<2:
        raise SystemExit("supply a runner accepting INPUT PATH OUTPUT, e.g. lean --run PathOccurrenceCheck.lean")
    with TemporaryDirectory(prefix="elf-nix-three.") as directory:
        exercise(Path(directory),sys.argv[1:])
