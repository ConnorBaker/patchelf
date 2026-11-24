"""Change one premise, rebuild the private command, run the same ELF reader and restore."""
from pathlib import Path
import hashlib, subprocess, sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode = True
from replay import HERE, programs, mark, observed

def main():
    editor = Path(sys.argv[1]).resolve()
    mod = editor/'Reback.lean'
    original = mod.read_bytes()
    assert original == (HERE/'Reback.lean').read_bytes()
    exe = editor/'.lake/build/bin/patchelf'
    def build():
        subprocess.run(['lake','build','patchelf'],cwd=editor,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
    try:
        for label,old,new in [
            ('stopped-BSS','let endFile := (l.file.stop+page-1)/page*page',
             'let endFile := if l.file.len < l.extent then l.file.stop else (l.file.stop+page-1)/page*page'),
            ('source-projection','Header.fileReaders fileTails support.ranges','Header.fileReaders ps support.ranges')]:
            with TemporaryDirectory() as tmp:
                folder = Path(tmp); src = folder/'lib.so'; dst = folder/'edited.so'
                def link(addr):
                    subprocess.run(['cc','-fuse-ld=bfd','-O2','-fPIC','-shared',f'-DWATCH={addr}',
                        '-Wl,--build-id=none,-z,noseparate-code,-z,max-page-size=4096,-rpath,/old/search',
                        HERE/'alias.c','-ldl','-o',src],check=True)
                    return bytearray(src.read_bytes())
                seed=link(0)
                ph = next(i+8 for i,r in programs(seed) if r[0]==2)
                rw = next(r for _,r in programs(seed) if r[:2]==(1,6))
                addr = rw[3]+rw[5]+32 if label=='stopped-BSS' else rw[3]-rw[2]+ph
                data=link(addr); mark(data,addr); src.write_bytes(data)
                assert original.count(old.encode())==1
                mod.write_bytes(original.replace(old.encode(),new.encode()))
                build()
                val=observed(src)
                dst.write_bytes(b'untouched')
                edited=subprocess.run([exe,'--no-clobber-old-sections','--set-soname','/old/search','--output',dst,src],
                                      capture_output=True)
                if label=='stopped-BSS':
                    assert edited.returncode==0 and val!=0 and observed(dst)==0
                    decision='accepted, guest now 0'
                else:
                    assert edited.returncode!=0 and b'changed mapped header reading' in edited.stderr
                    assert dst.read_bytes()==b'untouched'
                    decision='refused before publishing'
                print(label,hashlib.sha256(exe.read_bytes()).hexdigest(),'original',val,decision,flush=True)
    finally:
        mod.write_bytes(original)
        build()

if __name__=='__main__': main()
