"""Vary the referenced post-NUL byte with a complete second occurrence held fixed."""
import argparse, hashlib, json, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for key in ['editor','reader','sources','out']:
    p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args()
a.out.mkdir()
def cmd(*args):
    r=subprocess.run(args,capture_output=True,timeout=20)
    return [r.returncode,r.stdout.hex(),r.stderr.hex()]
def slots(data,n):
    sh=struct.unpack_from('<Q',data,40)[0]
    sz,count=struct.unpack_from('<HH',data,58)
    ss=[struct.unpack_from('<II4QII2Q',data,sh+i*sz) for i in range(count)]
    dyn,=[s for s in ss if s[1]==6];pool=ss[dyn[6]]
    for i in range(dyn[4],dyn[4]+dyn[5],16):
        t,j=struct.unpack_from('<QQ',data,i)
        if t==0:break
        if t in (15,29):
            assert j+n<=pool[5]
            return t,pool[4]+j,pool[4],pool[5]
    raise ValueError('missing linked path')
def observe(file,raw):
    data=file.read_bytes();t,i,_,_=slots(data,len(raw)+1)
    return {'hash':hashlib.sha256(data).hexdigest(),'linked':[t,i,data[i:i+len(raw)+1].hex()],
            'loaded':cmd(a.reader,file,str(len(raw)+1)),'printed':cmd(a.editor,'--print-rpath',file),'occurrences':data.count(raw+b'\0')}
report={}
for key,raw in [('head',b'\0tail\xfe'),('mid',b'/p\0tail\xff'),('same',b'/independent/sufficiently/long/lookup/path\0suffix')]:
    operand=a.out/(key+'.raw');operand.write_bytes(raw); wanted=raw+b'\0'
    for family in ['p0m0','p0m1','p1m0','p1m1']:
        for mode in ['run','force']:
            name=family+'-'+key+'-'+mode
            # Choose an independently constructed true source on which the requested slot is proven exact.
            origin=a.sources/(family+'-raw-move-'+key+'-'+mode+'.so')
            original=origin.read_bytes();t,i,base,n=slots(original,len(wanted))
            assert original[i:i+len(wanted)]==wanted
            assert cmd(a.reader,origin,str(len(wanted)))[:2]==[0,(str(t)+' '+wanted.hex()+'\n').encode().hex()]
            evidence={'origin':observe(origin,raw)}
            for control in ['selected-true','decoy-only']:
                b=bytearray(original); spare=b.find(wanted,i+len(wanted),base+n)
                assert spare>=i+len(wanted)
                b+=wanted
                if control=='decoy-only': b[i+raw.index(0)+1]^=1
                src=a.out/(name+'-'+control+'.so');src.write_bytes(b)
                initial=observe(src,raw);before=src.read_bytes();assert initial['occurrences']>=1
                assert initial['printed']==evidence['origin']['printed']
                assert (initial['linked'][2]==wanted.hex())==(control=='selected-true')
                assert bytes.fromhex(initial['loaded'][1]).strip().decode().split()[1]==initial['linked'][2]
                out=a.out/(name+'-'+control+'-edited.so');out.write_bytes(b'old destination')
                args=['--force-rpath'] if mode=='force' else []
                result=cmd(a.editor,*args,'--set-rpath','@'+str(operand),'--output',out,src)
                row={'inside_pool_copy':spare if spare!=-1 else None,'counts_before':initial,'edit':result,'preserved_destination':out.read_bytes()==b'old destination','identity':out.read_bytes()==before}
                if result[0]==0:row['after']=observe(out,raw)
                assert src.read_bytes()==before
                evidence[control]=row
            report[name]=evidence
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
