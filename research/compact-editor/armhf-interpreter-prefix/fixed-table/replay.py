"""Construct and inspect three fixed-PHT layouts on the upstream GNU ARMhf input."""
import argparse
import resource
import struct
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from placement_watch import FIXTURE, ROUTE, original, put, word

INTERP, PATH = (ROUTE[i].encode()+b'\0' for i in (3,5))


def entries(b):
    ph, sh = struct.unpack_from('<II', b, 28)
    ps, pn, ss, sn, ni = struct.unpack_from('<5H', b, 42)
    programs = [struct.unpack_from('<8I', b, ph+i*ps) for i in range(pn)]
    sections = [struct.unpack_from('<10I', b, sh+i*ss) for i in range(sn)]
    names = payload(b, sections[ni])
    return programs, {names[s[0]:names.index(0,s[0])].decode():s for s in sections}


def payload(b, section):
    return b[section[4]:section[4]+section[5]]


def layout(original_bytes, kind):
    b = bytearray(original_bytes)
    ps, sections = entries(b)
    sh = word(b, 32)
    def field(name, member):
        return sh+40*list(sections).index(name)+4*member
    for off in (field('.interp',5),52+2*32+16,52+2*32+20):
        put(b,off,len(INTERP))
    b[308:308+len(INTERP)] = INTERP
    rx, rw = [p for p in ps if p[0]==1]
    pool = payload(b,sections['.dynstr']) + PATH
    load = rw if kind=='trailer-rw' else rx
    if kind=='eof-rx':
        pos = len(b)
        b += pool
    elif kind=='debug-rx':
        donor = sections['.debug_line']
        pos = donor[4]
        put(b,field('.debug_line',4),len(b))
        b += payload(b,donor)
        b[pos:pos+len(pool)] = pool
    else:
        cut = rw[1]+rw[4]
        pos = rw[1]+rw[5]
        inserted = bytes(pos-cut)+pool
        for name,s in sections.items():
            if s[1]!=8 and s[4]>=cut:
                put(b,field(name,4),s[4]+len(inserted))
        sh += len(inserted)
        put(b,32,sh)
        b[cut:cut] = inserted
    va = load[2]+pos-load[1]
    n = pos+len(pool)-load[1]
    struct.pack_into('<II',b,52+32*ps.index(load)+16,n,n)
    struct.pack_into('<III',b,field('.dynstr',3),va,pos,len(pool))
    first = stop = sections['.dynamic'][4]
    while tag := word(b,stop):
        if tag in (5,10):
            put(b,stop+4,va if tag==5 else len(pool))
        stop += 8
    b[first:stop+16] = struct.pack('<II',29,len(pool)-len(PATH))+b[first:stop+8]
    return b


def pages(ps, q):
    maps = {}
    for t,off,va,_,fs,ms,flags,_ in ps:
        if t==1:
            for k in range(va//q,(va+ms-1)//q+1):
                maps[k] = (flags, off//q+k-va//q, va+fs if fs!=ms else None)
    return maps


def putfile(path,b):
    path.write_bytes(b)
    path.chmod(0o755)
    return path


def main(args,work):
    src = original(FIXTURE)
    source = putfile(work/'original',src)
    baseline,oldsections = entries(src)
    shelf = work/'guest-input'
    def run(b):
        putfile(shelf,b)
        return subprocess.run([args.qemu,'-L',args.guest,shelf],capture_output=True,
            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE,(0,0)))
    def mainReading(b,addr,store=False):
        ps,_ = entries(b)
        off, = [p[1]+0x8320-p[2] for p in ps if p[0]==1 and p[2]<=0x8320<p[2]+p[4]]
        b = bytearray(b)
        if store:
            struct.pack_into('<6HI',b,off,0x4802,0x2125,0x7001,0x7800,0x4770,0xbf00,addr)
        else:
            struct.pack_into('<4HI',b,off,0x4801,0x7800,0x4770,0xbf00,addr)
        return b
    result = {}
    for name,expected in [('source',(195,-11,52,0,-11)),('eof-rx',(195,95,52,0,-11)),
                          ('debug-rx',(0,-11,52,0,-11)),('trailer-rw',(0,-11,52,0,37))]:
        b = src if name=='source' else layout(src,name)
        ps,ss = entries(b)
        file = putfile(work/name,b)
        assert word(b,28)==52 and len(ps)==8 and baseline[1]==ps[1]
        assert all(payload(src,s)==payload(b,ss[n]) for n,s in oldsections.items()
                   if n not in ('.interp','.dynstr','.dynamic') and s[1]!=8)
        for form in ('info','rawline','decodedline'):
            query = ['readelf','--debug-dump='+form]
            assert subprocess.check_output(query+[source])==subprocess.check_output(query+[file])
        assert subprocess.check_output(['readelf','-WV',source])==subprocess.check_output(['readelf','-WV',file])
        if name!='source':
            ip, = [p for p in ps if p[0]==3]
            assert b[ip[1]:ip[1]+ip[4]]==payload(b,ss['.interp'])==INTERP
            dp, = [p for p in ps if p[0]==2]
            dyn=payload(b,ss['.dynamic'])
            assert dyn==b[dp[1]:dp[1]+dp[4]] and dp[2]==ss['.dynamic'][3]
            def prefix(data):
                words=list(struct.iter_unpack('<II',data))
                return words[:next(i for i,r in enumerate(words) if r[0]==0)+1]
            pool=ss['.dynstr']
            assert prefix(dyn)==[(29,65)]+[(t,pool[3] if t==5 else pool[5] if t==10 else v)
                for t,v in prefix(payload(src,oldsections['.dynamic']))]
            assert all(run(mainReading(b,i)).returncode==0 for i in range(0x1053c,0x10540))
            assert b'RUNPATH' in subprocess.check_output(['readelf','-dW',file])
            assert subprocess.check_output([args.editor,'--print-interpreter','--print-rpath','--print-needed',file]) == INTERP[:-1]+b'\n'+PATH[:-1]+b'\nlibc.so.6\n'
        assert (lambda r:(r.stdout,r.returncode))(run(b))==(b'Hello world\n',0)
        values = tuple(run(mainReading(b,va)).returncode for va in (0x899d,0x9d1c,0x801c,0x1053f))
        store = run(mainReading(b,ss['.dynstr'][3]+min(ss['.dynstr'][5]-1,65),True)).returncode
        assert (*values,store)==expected
        page_results = []
        for q in (4096,8192,16384,32768):
            old,new = pages(baseline,q),pages(ps,q)
            assert old.keys()<=new.keys()
            section=ss['.dynstr']
            for j in range(section[5]):
                va=section[3]+j
                flags,index,zero = new[va//q]
                assert index*q+va%q==section[4]+j and (zero is None or va<zero)
            page_results.append((len(new)-len(old),sum(old[k]!=new[k] for k in old),flags))
        if name in ('source','debug-rx'): assert page_results==[(0,0,5)]*4
        if name=='trailer-rw': assert page_results==[(0,1,6)]*4
        if name=='eof-rx': assert page_results==[(1,0,5)]+[(0,0,5)]*3
        print(name,len(b),sha256(b).hexdigest(),expected,page_results)
        result[name]=b
    if args.upstream:
        up=work/'upstream'
        subprocess.run([args.upstream,*ROUTE,'--output',up,source],check=True)
        data=up.read_bytes()
        ps,ss=entries(data)
        assert word(data,28)==52 and len(ps)==10
        assert run(data).stdout==b'Hello world\n' and run(mainReading(data,0x899d)).returncode==195
        assert run(mainReading(data,ss['.dynstr'][3]+65,True)).returncode==37
        print('upstream',len(data),sha256(data).hexdigest(),'writable loaded pool')
    if args.candidate:
        for label,addr,expected in [('ordinary',None,None),('tail',0x899d,195),('count',0x802c,8),('header',0x801c,52),('all',0x801c,52)]:
            b = bytearray(src) if addr is None else mainReading(src,addr)
            if addr is not None:
                struct.pack_into('<II',b,6140,addr,1)
                struct.pack_into('<H',b,6150,0xfff1)
            if label=='all':
                struct.pack_into('<II',b,6060,0x853c,0x8e30-0x853c)
                struct.pack_into('<H',b,6070,0xfff1)
            for typ,tool in [('reuse',args.candidate),('masked',args.masked)]:
                if not tool: continue
                out=work/'issued'
                out.write_bytes(b'sentinel')
                p=subprocess.run([tool,*ROUTE,'--output',out,putfile(work/'marked',b)],capture_output=True)
                refuse=(label=='all' and typ=='reuse') or (label=='count' and typ=='masked')
                assert (p.returncode!=0)==refuse,(label,typ,p.stderr)
                if refuse:
                    assert out.read_bytes()==b'sentinel'
                else:
                    r=run(out.read_bytes())
                    assert (r.stdout,r.returncode)==((b'Hello world\n',0) if addr is None else (b'',expected))
                    if typ=='reuse' and addr is None: assert out.read_bytes()==result['debug-rx']
                    if typ=='reuse' and label=='tail': assert entries(out.read_bytes())[1]['.dynstr'][4]==0x8d5
                print(typ,label,'refusal' if refuse else 'accepted')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['qemu','guest','editor']: parser.add_argument(name,type=Path)
    parser.add_argument('--upstream',type=Path)
    parser.add_argument('--candidate',type=Path)
    parser.add_argument('--masked',type=Path)
    with tempfile.TemporaryDirectory(prefix='arm-fixed-pht-') as tmp: main(parser.parse_args(),Path(tmp))
