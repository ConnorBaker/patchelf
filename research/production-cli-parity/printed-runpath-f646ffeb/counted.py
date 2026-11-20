"""Observe ordinary single, repeated and composed edits against bounded linked and native counted readers."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for name in ['editor','sources','reader','stub','path','seed-debug','seed-live','out']:
    p.add_argument('--'+name, type=Path, required=True)
a = p.parse_args()
a.out.mkdir()
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def cmd(*args):
    q = subprocess.run(args,capture_output=True,timeout=20)
    return {'exit':q.returncode,'stdout':q.stdout.hex(),'stderr':q.stderr.hex()}
def sections(data):
    pos, = struct.unpack_from('<Q',data,40)
    stride,n = struct.unpack_from('<HH',data,58)
    return [struct.unpack_from('<II4QII2Q',data,pos+i*stride) for i in range(n)]
def section_owners(data):
    ss=sections(data)
    result=[]
    for tab in ss:
        if tab[1]!=2:continue
        for off in range(tab[4],tab[4]+tab[5],tab[9]):
            _,info,_,shndx,value,_=struct.unpack_from('<IBBHQQ',data,off)
            if info & 15 == 3 and 0<shndx<len(ss):
                address=ss[shndx][3]
                result.append([shndx,value,address,value-address])
    return result
def linked(data,n):
    ss=sections(data)
    dy,=[s for s in ss if s[1]==6]
    pool=ss[dy[6]]
    out=[]
    for i in range(dy[4],dy[4]+dy[5],16):
        t,j=struct.unpack_from('<QQ',data,i)
        if not t:break
        if t in (15,29):
            off=pool[4]+j
            out.append({'tag':t,'index':j,'offset':off,'counted':data[off:off+max(0,min(n,pool[5]-j))].hex()})
    return out
def observe(file,raw,mode):
    n=len(raw)+1
    rows=linked(file.read_bytes(),n)
    desired=raw+b'\x00'
    tag=15 if mode=='force' else 29
    native=cmd(a.reader,file,str(n))
    printed=cmd(a.editor,'--print-rpath',file)
    path=cmd(a.path,file)
    return {'sha256':sha(file),'ei_osabi':file.read_bytes()[7],'linked':rows,'native':native,'print':printed,
            'link_map':path,'runtime_cstring':path['exit']==0 and bytes.fromhex(path['stdout'])==str(tag).encode()+b' '+raw.split(b'\x00')[0]+b'\n',
            'static_section_owners':section_owners(file.read_bytes()),'stub':cmd(a.stub,file),
            'exact_linked':[(r['tag'],r['counted']) for r in rows]==[(tag,desired.hex())],
            'exact_native':native['exit']==0 and bytes.fromhex(native['stdout'])==f'{tag} {desired.hex()}\n'.encode(),
            'prefix':printed['exit']==0 and bytes.fromhex(printed['stdout'])==raw.split(b'\x00')[0]+b'\n',
            'raw_occurrences':file.read_bytes().count(desired)}
def call(src, name, flags, raw, mode):
    dst=a.out/(name+'.so')
    dst.write_bytes(b'retain destination')
    q=cmd(a.editor,*flags,'--output',dst,src)
    record={'call':q,'untouched':dst.read_bytes()==b'retain destination'}
    if q['exit']==0: record['readback']=observe(dst,raw,mode)
    return dst,record
samples={'head':b'\x00tail\xfe','mid':b'/p\x00tail\xff','same':b'/independent/sufficiently/long/lookup/path\x00suffix'}
report={'binary':sha(a.editor),'reader':sha(a.reader),'sources':{},'requests':{},'debug':{}}
for typ,raw in samples.items():
    operand=a.out/('operand-'+typ)
    operand.write_bytes(raw)
    for src in sorted(a.sources.glob('p?m?.so')):
        family=src.stem
        old=src.read_bytes()
        report['sources'][family]=dict(sha256=sha(src),static_section_owners=section_owners(old),stub=cmd(a.stub,src),printed=cmd(a.editor,'--print-rpath',src),mapped=cmd(a.path,src))
        for mode in ['run','force']:
            name=f'{family}-{typ}-{mode}'
            args=['--set-rpath','@'+str(operand)]
            if mode=='force':args.insert(0,'--force-rpath')
            d,first=call(src,name,args,raw,mode)
            records={'first':first}
            if first['call']['exit']==0:
                _,second=call(d,name+'-repeat',args,raw,mode)
                records['repeat']=second
                records['repeat_identity']=second.get('readback',{}).get('sha256')==sha(d)
            for order,flags in [('abi-first',['--set-os-abi','linux',*args]),('abi-last',[*args,'--set-os-abi','linux']),('print-first',['--print-rpath',*args]),('print-last',[*args,'--print-rpath'])]:
                _,mixed=call(src,name+'-'+order,flags,raw,mode)
                records[order]=mixed
            if typ=='head' and mode=='run':
                _,bad=call(src,name+'-bad',['--print-rpath',*args,'--set-os-abi','invalid-abi'],raw,mode)
                records['invalid-osabi']=bad
            report['requests'][name]=records
        assert old==src.read_bytes()
for src,label in [(a.seed_debug,'separate-debug'),(a.seed_live,'live-nobits')]:
    for case,flags in [('plain-set',['--set-rpath','B']),('raw-set',['--set-rpath','@'+str(a.out/'operand-mid')]),('set-plus-abi',['--set-rpath','B','--set-os-abi','linux']),('print-set',['--print-rpath','--set-rpath','B']),('plain-print',['--print-rpath']),('remove',['--remove-rpath']),('print-remove',['--print-rpath','--remove-rpath']),('mixed',['--remove-rpath','--set-os-abi','linux']),('invalid',['--set-os-abi','invalid-abi','--remove-rpath'])]:
        dst=a.out/(label+'-'+case)
        dst.write_bytes(b'retain destination')
        result=cmd(a.editor,*flags,'--output',dst,src)
        report['debug'][label+'-'+case]={'source':sha(src),'result':result,'target':sha(dst),'source_equal':src.read_bytes()==dst.read_bytes(),'untouched':dst.read_bytes()==b'retain destination','differing_bytes':[i for i,(s,t) in enumerate(zip(src.read_bytes(),dst.read_bytes())) if s!=t][:32]}
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
