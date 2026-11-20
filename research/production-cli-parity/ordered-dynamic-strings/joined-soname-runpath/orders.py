"""Read both DYNAMIC tables of every emitted file and run a real apt and its loader."""
import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('before','cce','joined','c','apt','rootapt','providers','loader','out'):
 p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();a.out.mkdir();bindir=a.out/'bin';bindir.mkdir();(a.out/'lib').symlink_to(a.providers.parent)
def run(args):return subprocess.run(args,capture_output=True,timeout=30)
def sha(b):return hashlib.sha256(b).hexdigest()
def dynamic(b):
 def u(f,o):return struct.unpack_from('<'+f,b,o)[0]
 po=next(i for i in range(u('Q',32),u('Q',32)+56*u('H',56),56) if u('I',i)==2)
 so=next(i for i in range(u('Q',40),u('Q',40)+64*u('H',60),64) if u('I',i+4)==6)
 return [[pos,size,[(i-pos)//16 for i in range(pos,pos+size,16) if u('Q',i)==0]]
    for pos,size in [(u('Q',po+8),u('Q',po+32)),(u('Q',so+24),u('Q',so+32))]]
fixtures=[('stored',a.apt,'libc.so.6'),('fresh',a.rootapt,'$ORIGIN/../lib/pkgs')]
res={};programs=dict(source136=a.before,sourceCCE=a.cce,joint=a.joined,C=a.c)
for label,src,spelling in fixtures:
 initial=src.read_bytes()
 for key,exe in programs.items():
  fl={'s':['--set-soname','joint.so'],'p':['--set-rpath',spelling],
    'joint':['--set-soname','joint.so','--set-rpath',spelling],
    'print':['--print-soname','--set-soname','joint.so','--print-rpath','--set-rpath',spelling]}
  for order in [('joint',),('print',),('s','p'),('p','s')]:
   file=src;stages=[]
   for i,op in enumerate(order):
    dst=bindir/('-'.join((label,key,*order,str(i))));dst.write_bytes(b'sentinel')
    r=run([exe,*fl[op],'--output',dst,file]);row=dict(op=op,status=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.hex());stages.append(row)
    if r.returncode:
     assert dst.read_bytes()==b'sentinel';break
    data=dst.read_bytes();row['sha256']=sha(data);row['tables']=dynamic(data)
    assert all(t[2] for t in row['tables'])
    row['queries']=[run([a.c,'--print-soname',dst]).stdout.hex(),run([a.c,'--print-rpath',dst]).stdout.hex()]
    v=run([a.loader,dst,'--version']);listing=run([a.loader,'--list',dst]);row['launch']=[v.returncode,v.stdout.decode().strip(),v.stderr.decode().strip()]
    row['providers']=[listing.returncode,next((x.strip().split(' (')[0] for x in listing.stdout.decode().splitlines() if 'libapt-private.' in x),'')]
    file=dst
   res[label+'/'+key+'/'+'-'.join(order)]=stages
 assert src.read_bytes()==initial
print(json.dumps({'sources':{n:sha(s.read_bytes()) for n,s,_ in fixtures},'programs':{n:sha(f.read_bytes()) for n,f in programs.items()},'results':res},indent=2))
