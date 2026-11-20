"""Original and emitted mapped-word observations, nominal Lean probe, and guest outcomes."""
from pathlib import Path
from fixture import gen
import argparse,json,subprocess,hashlib,struct,re,tempfile,os
parse=argparse.ArgumentParser()
for k in ('base','spare','base-separate','spare-separate','lean','upstream','qemu','guest','lake','project','out'):
 parse.add_argument('--'+k,type=Path,required=True)
a={k:v.resolve() for k,v in vars(parse.parse_args()).items()};d=Path(tempfile.mkdtemp(prefix='overlaid implicit sites ',dir=a['out']))
env={k:os.environ[k] for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR') if k in os.environ}
def run(args,**kw):return subprocess.run(args,env=env,capture_output=True,text=True,timeout=30,cwd=kw.pop('cwd',d),**kw)
def sha(b):return hashlib.sha256(b).hexdigest()
def guest(p):p.chmod(0o755);return run([a['qemu'],'-L',a['guest'],p]).returncode
def observe(b):
 ph=struct.unpack_from('<I',b,28)[0];sz,n=struct.unpack_from('<HH',b,42)
 ps=[struct.unpack_from('<8I',b,ph+sz*i) for i in range(n)]
 def origins(va,width):
    owners=[];maps=[]
    for i,p in enumerate(ps):
        if p[0]!=1:continue
        if p[2]<=va and va+width<=p[2]+p[4]:owners.append(p[1]+va-p[2])
        start=p[2]//4096*4096;end=(p[2]+p[4]+4095)//4096*4096
        if start<=va and va+width<=end:
            assert p[1]%4096==p[2]%4096 and p[4]==p[5];maps.append(p[1]//4096*4096+va-start)
    assert len(owners)==1 and maps
    return owners[0],maps
 dynamic,=[p for p in ps if p[0]==2];_,which=origins(dynamic[2],dynamic[4]);off=which[-1];fields={}
 for pos in range(off,off+dynamic[4],8):
    k,v=struct.unpack_from('<II',b,pos)
    if not k:break
    fields[k]=v
 _,which=origins(fields[17],8);row=b[which[-1]:which[-1]+8];site,kind=struct.unpack('<II',row);assert kind==8 and fields[18]==fields[19]==8 and fields[0x6ffffffa]==1
 nominal,hist=origins(site,4);read=lambda pos:struct.unpack_from('<I',b,pos)[0]
 _,pool=origins(fields[5],fields[10]);path=bytes(b[pool[-1]+fields[29]:pool[-1]+fields[10]]).split(b'\0')[0].decode()
 return dict(nominal=nominal,nominal_value=read(nominal),origins=hist,mapped_value=read(hist[-1]),row=row.hex(),path=path)
rows=[];probe={}
for case,n,f in [('miss',0x2000,0),('overrefusal',0,0x2000),('both',0,0),('neither',0x2000,0x2000)]:
 src=d/case;b=gen(a['base'].read_bytes(),n,f);src.write_bytes(b)
 before=observe(b); assert guest(src)==35 and before['mapped_value']==before['nominal_value']==0x616161
 row=dict(source=sha(b),before=before,native_source=35,case=case,outputs={});probe[src]=before
 for writer in ('lean','upstream'):
    out=d/(case+'-'+writer);sent=b'keep destination';out.write_bytes(sent)
    r=run([a[writer],'--set-rpath','xx/bbb','--output',out,src])
    if writer=='lean' and n==0:
        assert r.returncode and 'overwrite an i386 relative addend' in r.stderr and out.read_bytes()==sent
        row['outputs'][writer]=dict(refusal=r.stderr.strip(),sentinel=True)
    else:
        assert r.returncode==0,r.stderr
        dest=observe(out.read_bytes());ret=guest(out)
        assert dest['row']==before['row'] and dest['path']=='xx/bbb' and ret==(88 if f==0 else 35)
        row['outputs'][writer]=dict(hash=sha(out.read_bytes()),after=dest,guest=ret);probe[out]=dest
 assert src.read_bytes()==b;rows.append(row)
args=[a['lake'],'env','lean','--run',Path(__file__).resolve().parent/'Probe.lean',*probe]
vals=run(args,cwd=a['project'],check=True).stdout.strip().splitlines();assert len(vals)==len(probe)
for (p,r),s in zip(probe.items(),vals,strict=True):assert s==f"Except.ok ({r['nominal']}, 4, {r['nominal_value']})"
ordinary=[]
for k in ('base','spare','base_separate','spare_separate'):
 for request in ['yy/aaa','xx/bbb']:
    dst=d/(k+request[:2]);dst.write_bytes(b'keep')
    r=run([a['lean'],'--set-rpath',request,'--output',dst,a[k]])
    if k=='base' and request=='xx/bbb':assert r.returncode and dst.read_bytes()==b'keep'
    else:
        assert r.returncode==0 and guest(dst)==35
        if k=='spare' and request=='xx/bbb':assert sha(dst.read_bytes())=='748bc9bd08742a34ed74ef1416168569b8f3d9926f0682f55979f3e878493957'
    ordinary.append(dict(case=k,request=request,exit=r.returncode,hash=sha(dst.read_bytes())))
print(json.dumps(dict(tools={k:sha(a[k].read_bytes()) for k in ['lean','qemu','upstream']},cases=rows,nominal_probes=len(vals),original_grid=ordinary),indent=2))
