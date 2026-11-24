"""Link an externally readable DYNAMIC tag on an otherwise normal versioned provider."""
import struct
import subprocess
from pathlib import Path

def owner(root, name):
    def run(*args, **kwargs):
        return subprocess.run(args, cwd=root, check=True, capture_output=True, **kwargs)
    (root/'exports.map').write_text('RELOC_1 {global: relocanswer; watch; local: *;};\n')
    (root/'owner.ld').write_text('SECTIONS { .dynamic : { *(.dynamic) *(.mark) } } INSERT BEFORE .got;\n')
    run('cc','-fPIC','-x','c','-','-c','-o','api.o',input=b'int relocanswer(void){return 73;}\n')
    delta = 0
    for _ in range(2):
        asm = ('.global watch\n.type watch,%object\n.section .mark,"aw",%progbits\n'
               f'.set watch,.{delta:+d}\n.size watch,1\n.section .note.GNU-stack,"",%progbits\n')
        run('cc','-x','assembler','-','-c','-o','owner.o',input=asm.encode())
        run('cc','-shared','-o',name,'api.o','owner.o','-Wl,-Towner.ld,--version-script=exports.map,'
            '--build-id=none,-soname,librelocanswer.so.1,-rpath,$ORIGIN/private')
        data=(root/name).read_bytes()
        p,=struct.unpack_from('<Q', data, 40)
        width,count=struct.unpack_from('<HH', data, 58)
        _,_,_,_,file,size,*_=next(s for s in
            (struct.unpack_from('<IIQQQQIIQQ',data,p+i*width) for i in range(count)) if s[1]==6)
        site=next(j for j in range(0,size,16) if struct.unpack_from('<Q',data,file+j)[0] ==29)
        delta=site-size
    return root/name

if __name__=='__main__':
    import sys
    owner(Path(sys.argv[1]),'watch.so')
