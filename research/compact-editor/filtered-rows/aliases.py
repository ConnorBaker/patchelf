"""Compare the two ordinary commands at an independent LOAD alias and at a shadow DYNAMIC page."""
import argparse
from pathlib import Path
from statistics import median
import struct
import subprocess
import sys
import tempfile
from time import monotonic_ns

sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'editor/tests'))
from comparison import library, run, sections
import debug_permissions


def layout(raw):
    ph, = struct.unpack_from('<Q',raw,32)
    stride,count = struct.unpack_from('<HH',raw,54)
    rows = [(k,struct.unpack_from('<II6Q',raw,k)) for k in range(ph,ph+stride*count,stride)]
    spare, = [k for k,p in rows if p[0]==0x6474e551]
    dyn, = [p for _,p in rows if p[0]==2]
    rw, = [p for _,p in rows if p[0]==1 and p[3]<=dyn[3]<p[3]+p[6]]
    return spare,dyn,rw


def compare(tools, directory, raw, command, expected, observed):
    source,dest=directory/'compare-input',directory/'compare-output'
    source.write_bytes(raw)
    source.chmod(0o755)
    assert subprocess.run([source]).returncode==expected
    for tool,change in zip(tools,observed):
        dest.write_bytes(b'sentinel')
        dest.chmod(0o755)
        result=run([tool,*command,'--output',dest,source],ok=False)
        assert (result.returncode==0)==(change is not None), (tool,command,result)
        if change is None:
            assert dest.read_bytes()==b'sentinel'
        else:
            pos,value=change
            assert dest.read_bytes()[pos]==value and subprocess.run([dest]).returncode==expected
        assert source.read_bytes()==raw


def timings(tools, directory):
    for count in (32,4096,16384):
        src=directory/'timing-source'
        library(src,'int f(void){return 71;}',f'-Wl,--spare-dynamic-tags={count+3},-soname,ok,-rpath,/drop')
        raw=bytearray(src.read_bytes())
        dyn,=[s for s in sections(raw)[2] if s[1]==6]
        pos,size=dyn[4:6]
        stop=next(i for i,(t,_) in enumerate(struct.iter_unpack('<QQ',raw[pos:pos+size])) if t==0)
        for i in range(count):
            struct.pack_into('<QQ',raw,pos+16*(stop+i),0x60001000,i)
        src.write_bytes(raw)
        times=[[],[]]
        outputs=[directory/'former',directory/'final']
        for n in range(9):
            for j in (n%2,1-n%2):
                now=monotonic_ns()
                run([tools[j],'--remove-rpath','--output',outputs[j],src])
                times[j].append((monotonic_ns()-now)/1e6)
            assert outputs[0].read_bytes()==outputs[1].read_bytes()
        print(count, 'rows, median ms', *(round(median(ts),2) for ts in times))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['reference','previous','selected']:
        p.add_argument(name,type=Path)
    p.add_argument("--timings",action="store_true")
    args=p.parse_args()
    tools=(args.previous.resolve(),args.selected.resolve())
    with tempfile.TemporaryDirectory(prefix='filtered-dynamic-') as tmp:
        w=Path(tmp)
        if args.timings:
            timings(tools,w)
        debug_permissions.check(args.reference.resolve(),tools[1],w,run)
        d=w/'debug-permissions'
        if not d.exists():
            return
        for name,delta in [('active',0),('equal',6),('consumed',None),('dormant',None)]:
            raw=bytearray((d/'watch-3').read_bytes())
            slot,dyn,_=layout(raw)
            base,size=dyn[2],dyn[5]
            stop=next(i for i,(tag,_) in enumerate(struct.iter_unpack('<QQ',raw[base:base+size])) if tag==0)
            spare=base+16*(stop+1)
            raw[spare:spare+32]=b'\xa5'*32
            off=base+delta if delta is not None else spare+(16 if name=='dormant' else 0)
            va=0x30000+off%65536
            struct.pack_into('<II6Q',raw,slot,1,4,off,va,va,1,1,65536)
            value={'active':29,'equal':0,'consumed':0,'dormant':165}[name]
            earlier=(off,value)
            compare(tools,w,raw,['--set-rpath','probe'],61,[earlier,earlier if raw[off]==value else None])
            print('prefix',name,raw[off],value)
        for copied in (False,True):
            raw=bytearray((d/'prepend').read_bytes())
            slot,dyn,rw=layout(raw)
            va=rw[3]+rw[6]
            page=4096
            origin=rw[2]//page*page
            assert va//page==rw[3]//page
            dst=origin+(65536*((len(raw)+65535)//65536) if copied else 0)
            raw+=bytes(max(0,dst+page-len(raw)))
            struct.pack_into('<II6Q',raw,slot,1,6,dst+va%page,va,va,1,1,page)
            if copied:
                raw[dst:dst+page]=raw[origin:origin+page]
            earlier=(dyn[2],(d/'watch-3').read_bytes()[dyn[2]])
            compare(tools,w,raw,['--remove-rpath'],60,[earlier,None if copied else earlier])
            print('removal copied page',copied)


if __name__=='__main__':
    main()
