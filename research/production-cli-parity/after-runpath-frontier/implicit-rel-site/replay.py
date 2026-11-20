"""Exercise the word read by R_386_RELATIVE, independently of its complete REL table."""
import argparse,hashlib,json,os,struct,subprocess,tempfile
from pathlib import Path
parse=argparse.ArgumentParser()
for k in ('as','ld','host-libs','guest','qemu','lean','upstream','out'):parse.add_argument('--'+k,type=Path,required=True)
a={k:v.resolve() for k,v in vars(parse.parse_args()).items()}
work=Path(tempfile.mkdtemp(prefix='shared addend ',dir=a['out']));here=Path(__file__).parent.resolve()
env={k:os.environ[k] for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR') if k in os.environ}
def run(args,env=env,check=True):return subprocess.run(args,cwd=work,env=env,capture_output=True,text=True,check=check,timeout=20)
toolenv=dict(env,LD_LIBRARY_PATH=str(a['host_libs']))
run([a['as'],'-o','callback.o',here/'callback.s'],toolenv)
def word(b,o):return struct.unpack_from('<I',b,o)[0]
def setword(b,o,v):struct.pack_into('<I',b,o,v)
def digest(b):return hashlib.sha256(b).hexdigest()
class Image:
 def __init__(self,b):
    self.b=b
    assert b[:6]==b'\x7fELF\x01\x01'
    base=word(b,28); size,count=struct.unpack_from('<HH',b,42)
    self.ph=[(base+i*size,struct.unpack_from('<8I',b,base+i*size)) for i in range(count)]
    (off,dy),=[p for p in self.ph if p[1][0]==2]
    self.slot={}
    for pos in range(dy[1],dy[1]+dy[4],8):
        tag=word(b,pos)
        if not tag:break
        assert tag not in self.slot;self.slot[tag]=pos+4
 def map(self,va,size):
    off,=[p[1]+va-p[2] for _,p in self.ph if p[0]==1 and p[2]<=va and va+size<=p[2]+p[4]]
    return off
 def tag(self,k):return word(self.b,self.slot[k])
 def role(self):
    assert self.tag(18)==self.tag(19)==8 and self.tag(0x6ffffffa)==1
    loc=self.map(self.tag(17),8); site=word(self.b,loc);assert word(self.b,loc+4)==8 and site%4==0
    return dict(va=self.tag(17),row=bytes(self.b[loc:loc+8]).hex(),site=site,addend=word(self.b,self.map(site,4)))
 def text(self,k):
    off=self.map(self.tag(5),self.tag(10))+self.tag(k)
    return bytes(self.b[off:]).split(b'\0',1)[0].decode()
def guest(path):return run([a['qemu'],'-L',a['guest'],path],check=False).returncode
def publish(p,b):p.write_bytes(b);p.chmod(0o755)
records=[]
for extra in (False,True):
    label='spare' if extra else 'base'
    seed=work/(label+'.seed')
    run([a['ld'],'-pie','--dynamic-linker','/lib/ld-linux.so.2','-rpath','xx/aaa',*(['--soname','axx/bbb'] if extra else []),
         '--build-id=none','--section-start=.funcA=0x616161','--section-start=.funcB=0x626262','-o',seed,'callback.o'],toolenv)
    syms={p[-1]:int(p[1],16) for s in run(['readelf','-sW',seed]).stdout.splitlines() if (p:=s.split()) and p[-1] in ('original','disp','pc_rva','_start')}
    old=Image(seed.read_bytes());shared=old.tag(5)+old.tag(29)+3
    assert shared%4==0 and old.b[old.map(shared,4):old.map(shared,4)+4]==b'aaa\0'
    common=bytearray(old.b)
    (ph,p),=[(pos,p) for pos,p in old.ph if p[0]==1 and p[2]<=shared and shared+4<=p[2]+p[4]]
    setword(common,ph+24,p[6]|2)
    setword(common,old.map(syms['disp'],4),old.tag(17));setword(common,old.map(syms['pc_rva'],4),syms['_start']+5)
    for alias in [True,False]:
        src=work/(label+('-alias' if alias else '-separate'));b=bytearray(common)
        setword(b,old.map(old.tag(17),8),shared if alias else syms['original']);publish(src,b)
        before=Image(b);r=before.role();assert guest(src)==35 and r['addend']==0x616161
        record=dict(source=digest(b),case=src.name,source_guest=35,before=r,outputs={})
        for writer in ['lean','upstream']:
            for request in ['xx/aaa','xx/bbb']:
                dst=work/(src.name+'-'+writer+'-'+request[-1])
                run([a[writer],'--set-rpath',request,'--output',dst,src]);dst.chmod(0o755)
                im=Image(dst.read_bytes());role=im.role();result=guest(dst)
                assert role['row']==r['row'] and role['va']==r['va'] and role['site']==r['site']
                assert im.text(29)==request and (not extra or im.text(14)=='axx/bbb')
                switched=alias and request=='xx/bbb'
                assert result==(88 if switched else 35) and role['addend']==(0x626262 if switched else 0x616161)
                record['outputs'][writer+'-'+request[-1]]=dict(target=digest(im.b),role=role,guest=result,request=request)
        if alias and extra:
            dst=work/'retarget';new=bytearray(b)
            setword(new,before.slot[29],before.tag(14)+1);publish(dst,new);v=Image(new)
            assert v.text(29)=='xx/bbb' and v.text(14)=='axx/bbb' and v.role()==r and guest(dst)==35
            changed=[i for i,(x,y) in enumerate(zip(new,b)) if x!=y];assert len(changed)==1
            record['retarget']=dict(target=digest(new),changed_offsets=changed,role=v.role(),runpath=v.text(29),soname=v.text(14),guest=35)
        assert src.read_bytes()==b;records.append(record)
print(json.dumps(dict(cases=records,tools={k:digest(a[k].read_bytes()) for k in ('qemu','as','ld','lean','upstream')},guest_loader=digest((a['guest']/'lib/ld-linux.so.2').read_bytes())),indent=2))
