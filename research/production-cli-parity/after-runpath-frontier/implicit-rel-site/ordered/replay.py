from pathlib import Path
import struct,subprocess,hashlib,json,os
import argparse,tempfile
args=argparse.ArgumentParser()
for k in ('as','ld','host-libs','guest','qemu','lean','out'):args.add_argument('--'+k,required=True,type=Path)
opt={k:v.resolve() for k,v in vars(args.parse_args()).items()}
d=Path(tempfile.mkdtemp(prefix='ordered REL ',dir=opt['out']))
here=Path(__file__).resolve().parent
env={k:os.environ[k] for k in ('HOME','PATH','TMPDIR','LANG','LC_ALL') if k in os.environ}
tools=dict(env,LD_LIBRARY_PATH=str(opt['host_libs']))
subprocess.run([opt['as'],'-o','program.o',here/'phases.s'],cwd=d,env=tools,check=True)
subprocess.run([opt['ld'],'-pie','--dynamic-linker','/lib/ld-linux.so.2','-rpath','xx/aaa','--build-id=none','-o','seed','program.o'],cwd=d,env=tools,check=True)
b=(d/'seed').read_bytes()
def word(b,o):return struct.unpack_from('<I',b,o)[0]
def write(b,o,v):struct.pack_into('<I',b,o,v&0xffffffff)
ph=word(b,28);psize,n=struct.unpack_from('<HH',b,42);ps=[struct.unpack_from('<8I',b,ph+psize*i) for i in range(n)]
def off(va):return next(p[1]+va-p[2] for p in ps if p[0]==1 and p[2]<=va<p[2]+p[4])
def init(va):
 p,=[p for p in ps if p[0]==1 and p[2]<=va<p[2]+p[5]]
 return b[p[1]+va-p[2]] if va<p[2]+p[4] else 0
dyn,=[p for p in ps if p[0]==2];tags={word(b,i):i+4 for i in range(dyn[1],dyn[1]+dyn[4],8)}
r=off(word(b,tags[17]));assert word(b,tags[18])==16 and word(b,tags[0x6ffffffa])==2
sy={a[-1]:int(a[1],16) for line in subprocess.check_output(['readelf','-sW',d/'seed'],text=True,env=env).splitlines() if (a:=line.split()) and a[-1] in ['normal','split','carry','site_rva','pc_rva','_start']}
out={}
for key,positions in [('normal',(0,0)),('normal',(0,2)),('split',(0,0)),('split',(0,2)),('carry',(0,1)),('carry',(1,0))]:
 gap=''.join(map(str,positions))
 va=sy[key];start=bytes(init(va+j) for j in range(8)); clone={}
 for steps in (0,1,2):
  x=bytearray(b);write(x,off(sy['pc_rva']),sy['_start']+5);write(x,off(sy['site_rva']),va);write(x,tags[0x6ffffffa],steps)
  for i in range(2):struct.pack_into('<II',x,r+8*i,va+positions[i],8 if i<steps else 0)
  p=d/f'{key}-{gap}-{steps}';p.write_bytes(x);p.chmod(0o755);t=d/(p.name+'.set')
  subprocess.run([opt['lean'],'--set-rpath','xx/bbb','--output',t,p],env=env,check=True);t.chmod(0o755)
  obs=[]
  for exe in [p,t]:
   raw=subprocess.check_output([opt['qemu'],'-L',opt['guest'],exe],env=env,timeout=20);bias=word(raw,0);sim=bytearray(start);reads=[]
   for i in range(steps):
    site=positions[i];value=word(sim,site);reads.append(value);write(sim,site,value+bias)
   assert sim==raw[4:] and bias!=0,(exe,bias,start,sim,raw)
   obs.append(dict(bias=hex(bias),reads=[hex(x) for x in reads],final=sim.hex(),file=hashlib.sha256(exe.read_bytes()).hexdigest()))
  clone[steps]=obs
 out[f'{key}-{gap}']=dict(initial=start.hex(),physical=b[off(va):off(va)+8].hex(),runs=clone)
for key,directions in out.items():
 # The independently executed one-row twin records the intermediate memory image.
 for i in (0,1):
  runs=directions['runs']
  assert len({x[i]['bias'] for x in runs.values()})==1
  if key=='split-00':assert runs[0][i]['final'][:8]=='347f0000' and directions['physical'][:8]=='347ffeca'
for i in (0,1):assert out['carry-01']['runs'][2][i]['final']!=out['carry-10']['runs'][2][i]['final']
print(json.dumps(out,indent=2))
