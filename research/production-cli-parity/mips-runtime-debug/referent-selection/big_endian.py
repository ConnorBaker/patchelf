"""Observe a real big-endian MIPS debugger write through an allocating edit."""
import argparse, hashlib, json, shutil, struct, subprocess
from pathlib import Path
from debug import inspect
parser=argparse.ArgumentParser()
for k in ['out','suite','f233','upstream','corrected']:parser.add_argument('--'+k,required=True,type=Path)
a=parser.parse_args();out=a.out.resolve();out.mkdir();suite=a.suite.resolve()
qemu=suite/'usr/bin/qemu-mips-static'; libs=suite/'automake/tests';sysroot=suite/'be/usr/mips-linux-gnu'
source=libs/'main'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def parsed(bs):
    assert bs[:6]==b'\x7fELF\x01\x02' and struct.unpack_from('>H',bs,18)[0]==8
    ph,sh=struct.unpack_from('>II',bs,28)
    ps,pn,ss,sn,ni=struct.unpack_from('>HHHHH',bs,42)
    phdrs=[struct.unpack_from('>8I',bs,ph+i*ps) for i in range(pn)]
    sections=[struct.unpack_from('>10I',bs,sh+i*ss) for i in range(sn)]
    ns=sections[ni];pool=bs[ns[4]:ns[4]+ns[5]]
    named,=[s[3] for s in sections if pool[s[0]:].split(b'\0',1)[0]==b'.rld_map']
    dyn,=[p for p in phdrs if p[0]==2]
    rows={}
    for i in range(dyn[4]//8):
        pos=dyn[1]+8*i;t,v=struct.unpack_from('>II',bs,pos)
        if not t:break
        if t in [0x70000016,0x70000035]:
            assert t not in rows
            addr=dyn[2]+8*i
            rows[t]=(v if t==0x70000016 else (v+addr)%2**32,pos+4,addr)
    owners=[p for p in phdrs if p[0]==1 and p[6]&2 and p[2]<=named and named+4<=p[2]+p[4]]
    owner,=owners
    alt=((owner[2]+owner[4]+4095)//4096)*4096
    assert alt+4<=owner[2]+owner[5] and alt!=named
    return named,alt,rows
assert sha(source)=='648648375badfc80db5b5699ad8f50152666523405ad1674194f16ac8946e833'
original=source.read_bytes(); named,alt,rs=parsed(original)
tags=[0x70000016,0x70000035];assert all(rs[t][0]==named for t in tags)
def observation(p):
    _,_,r=parsed(p.read_bytes())
    g=subprocess.run([qemu,'-L',sysroot,'-E',f'LD_LIBRARY_PATH={libs}',p],capture_output=True,text=True,timeout=10)
    d=inspect(p,qemu,sysroot,libs,named,alt) if g.returncode==46 else None
    return dict(sha=sha(p),ABS=r[tags[0]][0],REL=r[tags[1]][0],guest=[g.returncode,g.stdout,g.stderr.replace(str(p),'{file}')],debugger=d)
results={}
for label,patch in [('original',[]),('both-alternate',tags),('relative-alternate',[tags[1]])]:
    b=bytearray(original)
    for t in patch:
        _,pos,va=rs[t];struct.pack_into('>I',b,pos,alt if t==tags[0] else (alt-va)%2**32)
    src=out/(label+'-source');src.write_bytes(b);src.chmod(0o755)
    obs=observation(src); results[label]={'source':obs}
    def assert_at(obs,which):
        d=obs['debugger'];other='named' if which=='alternate' else 'alternate'
        assert obs['guest']==[46,'Hello World\nThis is foo()!\nThis is bar()!\nResult is 46\n','']
        assert d['stop']=='T05' and d[which]!='0x0' and d[other]=='0x0' and list(d['pointed_r_version'].values())==[1]
    assert_at(obs,'alternate' if patch else 'named')
    for editor in ['f233','upstream','corrected']:
        target=out/(label+'-'+editor);shutil.copy2(src,target)
        subprocess.run([getattr(a,editor).resolve(),'--force-rpath','--set-rpath','/new/location',target],check=True,capture_output=True)
        after=observation(target);results[label][editor]=after
        if editor=='upstream' and after['debugger'] is None:
            assert after['guest'][0]==1 and 'requires more than reserved virtual address space' in after['guest'][2]
        else:assert_at(after,'alternate' if patch and editor=='corrected' else 'named')
        assert after['ABS']==obs['ABS']
        assert after['REL']==(obs['REL'] if editor=='corrected' else named)
report={'named':named,'alternate':alt,'tools':{k:sha(getattr(a,k)) for k in ['f233','upstream','corrected']},
        'emulator':sha(qemu),'loader':sha(sysroot/'lib/ld.so.1'),'cases':results}
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print('Three sources and nine actual edits checked. Count successful debugger captures in receipt.')
