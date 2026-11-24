import os,struct,sys,subprocess as sp
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from packages import decode,process,old,new
def check(folder,*editors):
    src=folder/'original.so'
    _,rows,d,v=decode(src)
    original=bytearray(src.read_bytes()); sh=struct.unpack_from('<Q',original,40)[0]
    stride,n=struct.unpack_from('<HH',original,58)
    section=next(x for x in range(sh,sh+n*stride,stride) if struct.unpack_from('<I',original,x+4)[0]==2)
    # A separate static section reads the same file word as GNU vn_file.
    struct.pack_into('<Q',original,section+24,rows['version'][1])
    struct.pack_into('<Q',original,section+32,24)
    struct.pack_into('<II',original,section+40,d[6],0)
    struct.pack_into('<Q',original,section+48,4)
    alias=folder/'version-alias.so'; alias.write_bytes(original)
    assert process(src)==process(alias)
    sym=sp.check_output(['readelf','-sW',alias],text=True).split("Symbol table '.symtab'",1)[1]
    assert old in sym
    print('static',sym.strip().splitlines()[-1].strip(),'guest',process(alias))
    for exe in editors:
        out=folder/'out-alias';out.write_bytes(b'sentinel')
        p=sp.run([exe,'--replace-needed',old,new,'--output',out,alias],capture_output=True)
        print(p.returncode,p.stderr.strip());assert p.returncode and out.read_bytes()==b'sentinel'
if __name__=='__main__': check(Path(sys.argv[1]).resolve(),*map(os.path.abspath,sys.argv[2:]))
