"""Compile an AArch64 PIE with an actual COUNTed relative callback and read the elected table."""
from pathlib import Path
import argparse,json,os,subprocess,tempfile,hashlib,struct
p=argparse.ArgumentParser()
p.add_argument('--tool',action='append',nargs=3,metavar=('LABEL','BINARY','EXPECT'),required=True)
p.add_argument('--out',type=Path,required=True)
a=p.parse_args();d=Path(tempfile.mkdtemp(prefix='relative callback ',dir=a.out.resolve()));here=Path(__file__).parent.resolve()
env={k:os.environ[k] for k in ['PATH','LANG','LC_ALL','HOME','TMPDIR'] if k in os.environ}
def run(args,check=True):return subprocess.run(args,cwd=d,env=env,capture_output=True,text=True,check=check,timeout=25)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def at(fmt,data,pos):return struct.unpack_from('<'+fmt,data,pos)
class ELF:
 def __init__(self,b):
    self.b=b;self.ph=[at('II6Q',b,at('Q',b,32)[0]+i*at('H',b,54)[0]) for i in range(at('H',b,56)[0])]
    dy,=[r for r in self.ph if r[0]==2];self.rows={}
    for o in range(dy[2],dy[2]+dy[5],16):
        k,v=at('QQ',b,o)
        if k==0:break
        assert k not in self.rows;self.rows[k]=(o,v)
    sh=at('Q',b,40)[0];size,n,idx=at('HHH',b,58);ss=[at('II4Q2I2Q',b,sh+i*size) for i in range(n)]
    ns=ss[idx][4];self.sh={b[ns+r[0]:].split(b'\0',1)[0]:r for r in ss}
 def file(self,va,size):
    off,=[p[2]+va-p[3] for p in self.ph if p[0]==1 and p[3]<=va and va+size<=p[3]+p[5]]
    return off
 def selected(self):
    va=self.rows[7][1]; size=self.rows[8][1]; assert size==self.rows[9][1]==24 and self.rows[0x6ffffff9][1]==1
    off=self.file(va,size); row=at('QQq',self.b,off)
    assert row[1]==1027
    return dict(va=va,offset=off,site=row[0],info=row[1],addend=row[2],bytes=self.b[off:off+24].hex())
seed=d/'seed'
run(['cc','-nostdlib','-fPIE','-pie','-Wl,-rpath,/original','-Wl,--build-id=none','-o',seed,here/'start.s'])
e=ELF(seed.read_bytes());role=e.selected();alt=e.sh[b'.other_rows'];assert alt[1]==1 and alt[5]==24
syms={l.split()[-1]:int(l.split()[1],16) for l in run(['readelf','-sW',seed]).stdout.splitlines() if l.split() and l.split()[-1] in ['provider_a','provider_b']}
res=dict(seed=sha(seed),control=role,tools={},cases=[])
for label,sym in [('equal','provider_a'),('unequal','provider_b')]:
    b=bytearray(e.b);b[alt[4]:alt[4]+24]=b[role['offset']:role['offset']+24];struct.pack_into('<q',b,alt[4]+16,syms[sym]);struct.pack_into('<Q',b,e.rows[7][0]+8,alt[3])
    src=d/label;src.write_bytes(b);src.chmod(0o755);old=ELF(bytes(b)).selected();before=run([src],False).returncode;assert before==(35 if label=='equal' else 88)
    for name,binpath,expect in a.tool:
        tool=Path(binpath).resolve();res['tools'][name]=sha(tool)
        for k,cmd in [('identity',['--set-rpath','/original']),('short',['--set-rpath','/new']),('long',['--set-rpath','/'+'n'*6000]),('remove',['--remove-rpath'])]:
            target=d/(label+'-'+name+'-'+k);run([tool,*cmd,'--output',target,src]);target.chmod(0o755)
            rval=run([tool,'--print-rpath',target]).stdout.rstrip('\n');assert rval==('' if k=='remove' else cmd[-1])
            new=ELF(target.read_bytes()).selected();after=run([target],False).returncode;assert after==(35 if expect=='redirect' and k=='long' else before),(name,label,k,after)
            if expect=='preserve':assert old['bytes']==new['bytes']
            if k=='long' and expect=='redirect':assert new['bytes']==role['bytes']
            assert src.read_bytes()==b
            res['cases'].append(dict(tool=name,case=label,edit=k,source=sha(src),source_role=old,source_native=before,target=sha(target),target_role=new,target_native=after))
print(json.dumps(res,indent=2))
