import hashlib,os,struct,subprocess as sp,sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from compare import package,inspect,run,environment,OLD,NEW
def watch(blob, lane):
    b=bytearray(blob); off=struct.unpack_from("<Q",b,40)[0]; step,n,k=struct.unpack_from("<HHH",b,58)
    ss=[struct.unpack_from("<II4QII2Q",b,off+j*step) for j in range(n)]
    def z(base,i): return b[base+i:b.index(0,base+i)]
    (ix,v),=[(j,s) for j,s in enumerate(ss) if z(ss[k][4],s[0])==b".gnu.version_r"]
    for symbols in [2,11]:
        sym,=[s for s in ss if s[1]==symbols]; names=ss[sym[6]]
        row,=[i for i in range(sym[4],sym[4]+sym[5],sym[9]) if z(names[4],struct.unpack_from("<I",b,i)[0])==b"watched"]
        assert b[row+4]&15==1 and struct.unpack_from("<Q",b,row+16)[0]==1
        struct.pack_into("<HQ",b,row+6,ix,v[3]+4+lane)
    return bytes(b)

def values(b):
    return tuple(map(int,run([sys.executable,"-c","import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.bound(),ctypes.c_ubyte.in_dll(d,'watched').value)",b],b.parent,env=environment()).split()))

def make(w,exe):
    p=w/'original';p.mkdir();path=package(p,True,"unsigned char watched=127;\n")
    q=w/'installed';p.rename(q); p=q; original=(p/'source.so').read_bytes()
    for name, lane in [('independent',None),('high',1),('low',0)]:
        raw=original if lane is None else watch(original,lane)
        src=p/(name+'.so');src.write_bytes(raw);out=p/(name+'.out')
        inds,names,pool,base=inspect(src)
        assert names==(path,OLD,OLD) and inds[1]==inds[2]
        captured=values(src); assert captured[0]==17
        # Independent numeric reference: find the first resident terminated spelling,
        # then encode only the two source words selected by GNU's linked tables.
        shoff,=struct.unpack_from('<Q',raw,40); stride,count=struct.unpack_from('<HH',raw,58)
        sections=[struct.unpack_from('<II4QII2Q',raw,shoff+j*stride) for j in range(count)]
        vs,=[s for s in sections if s[1]==0x6ffffffe]; dy,=[s for s in sections if s[1]==6]
        needed,=[i+8 for i in range(dy[4],dy[4]+dy[5],16) if struct.unpack_from('<Q',raw,i)[0]==1]
        outcomes=[]
        for requested in [b'watched',*(OLD[j:] for j in range(1,len(OLD)))]:
            to=pool.index(requested+b'\0')
            prediction=bytearray(raw)
            struct.pack_into('<Q',prediction,needed,to);struct.pack_into('<I',prediction,vs[4]+4,to)
            root=p/path.decode().removeprefix('$ORIGIN/')
            newProvider=root/requested.decode()
            if not newProvider.exists(): newProvider.symlink_to(NEW.decode())
            args=[exe,'--replace-needed',OLD,requested,'--output',out,src]
            out.write_bytes(b'sentinel'); cp=sp.run(args,capture_output=True)
            if lane!=0:
                assert cp.returncode==0 and out.read_bytes()==prediction,cp.stderr
                assert values(out)==(43,captured[1])
                oi,on,op,ob=inspect(out);assert oi==(inds[0],to,to) and on==(path,requested,requested) and op==pool and ob==base
                withPrint=p/(name+'.printed')
                obs=run([exe,'--print-rpath','--print-needed',*args[1:-2],withPrint,src],p)
                assert obs==path+b'\n'+OLD+b'\n' and withPrint.read_bytes()==prediction
                if requested==NEW:
                    moved=newProvider.with_name('withdrawn')
                    newProvider.rename(moved)
                    gone=sp.run([sys.executable,'-c','import ctypes,sys;ctypes.CDLL(sys.argv[1])',out],env=environment(),capture_output=True)
                    moved.rename(newProvider)
                    assert gone.returncode and requested+b': cannot open shared object file' in gone.stderr
            else:
                assert cp.returncode==1 and b'name assignment changes observed storage' in cp.stderr and out.read_bytes()==b'sentinel'
                # The otherwise exact output is a live discriminator for this source.
                counter=p/'counter.so';counter.write_bytes(prediction)
                assert values(counter)==(43,to)
            outcomes.append(to)
        print(name,hashlib.sha256(raw).hexdigest(),inds,captured,('accepted' if lane!=0 else 'declined'),outcomes,flush=True)
if __name__=='__main__':make(Path(sys.argv[1]),sys.argv[2])
