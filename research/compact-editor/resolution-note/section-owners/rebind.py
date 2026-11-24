"""Read a named build-id's position and bytes before and after single-owner retargeting."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
sys.dont_write_bytecode=True
import runpy
_model=runpy.run_path(str(Path(__file__).with_name("replay.py")))
BUILD,SET,HERE,PROPERTY,cache,gnu_notes,named,request,rows=(_model[k] for k in ("BUILD","SET","HERE","PROPERTY","cache","gnu_notes","named","request","rows"))


def main(d,old,rebind,cpp):
    src=d/'sub.so'
    cache.build(src)
    read=d/'coordinate'
    observe=d/'observe'
    subprocess.run(['cc',HERE/'section-coordinate.c','-o',read],check=True)
    subprocess.run(['cc',HERE/'observe.c','-ldl','-o',observe],check=True)
    monitor=cache.monitor(d)
    note,= [r for k,r in named(src.read_bytes()) if k==b'.note.gnu.build-id']
    def fixed(f): return subprocess.run([read,f,'.note.gnu.build-id',str(note[4])],capture_output=True,text=True)
    assert fixed(src).returncode==0
    for label,tool in [('old',old),('rebind',rebind)]:
        out=d/(label+'.so')
        assert not request(tool,BUILD,src,out)
        n=len(rows(out.read_bytes()))
        seen=fixed(out)
        print(label,'headers',n,'fresh named file and virtual origins',seen.stdout.strip(),'reader exit',seen.returncode)
        assert n==len(rows(src.read_bytes()))+1 and seen.returncode==(label=='rebind')
        assert gnu_notes(observe,out)==gnu_notes(observe,src)
        saved,status=cache.read_notes(monitor,out)
        assert status==1 and saved
        successor=d/'successor.so'
        for follow in (rebind,cpp):
            error=request(follow,SET,out,successor)
            if follow==cpp and label=='old':
                assert 'non-contiguous SHT_NOTE' in error
            else:
                assert not error and cache.read_notes(monitor,successor)==(saved,0 if follow==cpp else 1)
    prop=d/'property.so'
    subprocess.run(['cc','-shared','-nostartfiles','-fPIC','-mbranch-protection=standard','-Wl,-z,force-bti',
         '-Wl,--build-id=none','-Wl,-rpath,/old/search','-x','c','-','-o',prop],
         input='#include <unistd.h>\nint package_status(void){return getpid()>0;}\n',text=True,check=True)
    b=bytearray(prop.read_bytes())
    pt,p=next((at,r) for at,r in rows(b) if r[0]==4)
    assert any(r[0]==PROPERTY and r[2:]==p[2:] for _,r in rows(b))
    struct.pack_into('<Q',b,pt+48,4)
    prop.write_bytes(b)
    assert cache.read_notes(monitor,prop)==(None,1)
    orig=gnu_notes(observe,prop)
    for label,tool in [('old',old),('rebind',rebind)]:
        out=d/'property-out.so'
        err=request(tool,BUILD,prop,out)
        if label=='rebind': assert 'no uniquely owned PT_NOTE' in err
        else: assert not err and gnu_notes(observe,out)==orig and cache.read_notes(monitor,out)[1]==1
        print('shared property only',label,err or 'published with original property value')
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as td: main(Path(td),*(Path(s).resolve() for s in sys.argv[1:]))
