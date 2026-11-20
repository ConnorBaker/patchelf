"""Run a counted REL callback with equal or distinct destinations under a real guest loader."""
from pathlib import Path
import argparse,hashlib,json,os,struct,subprocess,tempfile
p=argparse.ArgumentParser()
for k in ('as','ld','host-tools-libs','guest-prefix','qemu','fixed','upstream','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a=vars(a);a={k:v.resolve() for k,v in a.items()}
d=Path(tempfile.mkdtemp(prefix='implicit callback ',dir=a['out'])); here=Path(__file__).resolve().parent
env={k:os.environ[k] for k in ('HOME','LANG','LC_ALL','PATH','TMPDIR') if k in os.environ}
def run(args,**kwargs):return subprocess.run(args,cwd=d,env=kwargs.pop('env',env),capture_output=True,text=True,timeout=25,**kwargs)
toolenv=dict(env,LD_LIBRARY_PATH=str(a['host_tools_libs']))
run([a['as'],'-o','seed.o',here/'start32.s'],env=toolenv,check=True)
run([a['ld'],'-pie','--dynamic-linker','/lib/ld-linux.so.2','-rpath','/original','--build-id=none','-o','seed','seed.o'],env=toolenv,check=True)
raw=(d/'seed').read_bytes()
syms={l.split()[-1]:int(l.split()[1],16) for l in run(['readelf','-sW','seed'],check=True).stdout.splitlines() if l.split() and l.split()[-1] in ('provider_a','provider_b','callback_a','callback_b')}
def u(b,off):return struct.unpack_from('<I',b,off)[0]
def resources(b):
    assert b[:6]==b'\x7fELF\x01\x01'
    so=u(b,32);es,n,ix=struct.unpack_from('<HHH',b,46)
    ss=[struct.unpack_from('<10I',b,so+i*es) for i in range(n)]
    ns=ss[ix][4];secs={bytes(b[ns+r[0]:]).split(b'\0',1)[0]:r for r in ss}
    ps,pc=struct.unpack_from('<HH',b,42);ph=[struct.unpack_from('<8I',b,u(b,28)+ps*i) for i in range(pc)]
    dy,=[r for r in ph if r[0]==2];tags={}
    for i in range(dy[1],dy[1]+dy[4],8):
        k,v=struct.unpack_from('<II',b,i)
        if not k:break
        tags[k]=(i+4,v)
    def mapped(va,n):
        offset,=[r[1]+va-r[2] for r in ph if r[0]==1 and r[2]<=va and va+n<=r[2]+r[4]]
        return offset
    return secs,tags,mapped
def observe(b):
    _,t,m=resources(b);va=t[17][1];assert t[18][1]==t[19][1]==8 and t[0x6ffffffa][1]==1
    site,info=struct.unpack_from('<II',b,m(va,8));assert info==8
    return dict(va=va,site=site,info=info,implicit=u(b,m(site,4)))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def native(f):return run([a['qemu'],'-L',a['guest_prefix'],f]).returncode
sec,t,m=resources(raw);alt=sec[b'.other_rows'];assert alt[5]==8
rows=[]
for label,site,value in [('equal','callback_a',35),('unequal','callback_b',88)]:
    b=bytearray(raw)
    struct.pack_into('<I',b,m(syms['callback_b'],4),syms['provider_b'])
    struct.pack_into('<II',b,alt[4],syms[site],8);struct.pack_into('<I',b,t[17][0],alt[3])
    f=d/label;f.write_bytes(b);f.chmod(0o755);assert native(f)==value;old=observe(b)
    for tool in ['fixed','upstream']:
        for k,opts in [('identity',['--set-rpath','/original']),('short',['--set-rpath','/new']),('long',['--set-rpath','/'+'n'*6000]),('remove',['--remove-rpath'])]:
            dst=d/(tool+label+k);dst.write_bytes(b'keep');r=run([a[tool],*opts,'--output',dst,f])
            row=dict(source=sha(f),source_elected=old,source_guest=value,case=label,tool=tool,edit=k,exit=r.returncode)
            if k=='long' and tool=='fixed':
                assert r.returncode and 'requires allocation' in r.stderr and dst.read_bytes()==b'keep';row['error']=r.stderr.strip()
            else:
                assert r.returncode==0,(tool,label,k,r.stderr);dst.chmod(0o755)
                q=native(dst);assert q==(35 if k=='long' else value),(tool,label,k,q)
                row.update(target=sha(dst),target_elected=observe(dst.read_bytes()),target_guest=q)
            assert f.read_bytes()==b;rows.append(row)
print(json.dumps({'tools':{k:sha(a[k]) for k in ('qemu','as','ld','fixed','upstream')},'loader':sha(a['guest_prefix']/'lib/ld-linux.so.2'),'cases':rows},indent=2))
