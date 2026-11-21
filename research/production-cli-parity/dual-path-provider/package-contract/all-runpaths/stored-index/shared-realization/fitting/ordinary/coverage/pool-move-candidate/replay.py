"""Literal ordinary CLI controls; supplied binaries, no builds."""
import argparse,ctypes,hashlib,json,os,runpy,stat,struct,subprocess,sys,time,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('candidate',type=Path);parser.add_argument('baseline',type=Path);parser.add_argument('reference',type=Path)
parser.add_argument('--inputs',type=Path,help='directory holding the three SHA-bound genuine originals')
parser.add_argument('--record',type=Path,help='write fresh finite results, with measured timings')
a=parser.parse_args()
new,old,cpp=[x.resolve()for x in [a.candidate,a.baseline,a.reference]]
reader=runpy.run_path(str(HERE/'Independent.py'));obs=reader['observe']
EXPECTED={'libzstd.so.1.5.7': 'e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f', 'libz.so.1.3.2': 'c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7', 'bash': '7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'}
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(new.read_bytes())=='e09d100b03777b23a00b6370dd4ac800b8bbfdc07adf88f90945799aa7f40cbd'
assert sha(old.read_bytes())=='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
assert sha(cpp.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
with tempfile.TemporaryDirectory(prefix='ordinary-force-pool-replay-')as tmp:
 S=Path(tmp)
 inputs=S/'inputs';inputs.mkdir()
 for name in ['libzstd.so.1.5.7','libz.so.1.3.2','bash']:
  source=(a.inputs/name)if a.inputs else ((Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash'))if name=='bash'else Path.home()/'.mamba/envs/handheld/lib'/name)
  data=source.read_bytes();assert sha(data)==EXPECTED[name],name;(inputs/name).write_bytes(data)
 z=bytearray((inputs/'libzstd.so.1.5.7').read_bytes())
 for name,offset,value,size in [('bad-type',16,1,2),('other-machine',18,62,2),('bad-version',20,2,4)]:
  b=bytearray(z);b[offset:offset+size]=value.to_bytes(size,'little');(inputs/name).write_bytes(b)
 b=bytearray(z);_,ph,_,_,_=obs(inputs/'libzstd.so.1.5.7');load,=[x for x in ph if x[0]==1 and x[1]&6==4];cut=load[2]+load[5];assert b[cut]==0;b[cut]=127;(inputs/'occupied-gap').write_bytes(b)
 b=bytearray(z);pool=obs(inputs/'libzstd.so.1.5.7')[0];at=b.index(b'$ORIGIN/\0',pool[4],pool[4]+pool[5]);b[at:at+8]=b'/gone/x/';(inputs/'obsolete').write_bytes(b)
 (inputs/'trailer').write_bytes(z+b'opaque-package-trailer\0\x00\xff')
 results=[]
 def run(label,source,extra=[],text='$ORIGIN/../lib',require_same=False,upstream=False,bad_dest=False):
  src=inputs/source;before=sha(src.read_bytes());rs={}
  for kind,exe in [('old',old),('candidate',new)]+([('upstream',cpp)]if upstream else []):
   out=S/(label+'.'+kind)
   if bad_dest:out=S/'missing-parent'/out.name
   else:out.write_bytes(b'sentinel');out.chmod(0o640)
   args=['--force-rpath','--set-rpath',text,*extra,'--output',str(out),str(src)]
   t=time.monotonic();p=subprocess.run([exe,*args],capture_output=True,timeout=30)
   r={'exit':p.returncode,'seconds':time.monotonic()-t,'stdout':p.stdout.decode(errors='backslashreplace'),
     'stderr':p.stderr.decode(errors='backslashreplace').replace(str(out),'<output>').replace(str(S),'<stage>')}
   if out.exists():
    data=out.read_bytes();r.update(sha=sha(data),size=len(data),mode=stat.S_IMODE(out.stat().st_mode),sentinel=data==b'sentinel')
    if p.returncode==0:
     r['names']=[(t,n.decode(errors='backslashreplace'))for t,n in obs(out)[2]]
     r['oldNullOccurrences']=data.count(b'$ORIGIN/\0');r['obsoleteNullOccurrences']=data.count(b'/gone/x/\0')
     r['validate']=subprocess.run([new,'validate',out],capture_output=True).returncode
   rs[kind]=r
  assert before==sha(src.read_bytes())
  if require_same:
   a,b=rs['old'],rs['candidate'];assert (a['exit'],a['stdout'],a['stderr'],a.get('sha'),a.get('mode'))==(b['exit'],b['stdout'],b['stderr'],b.get('sha'),b.get('mode')),(label,rs)
  results.append({'case':label,'sourceSHA':before,'args':[x.replace(str(S),'<stage>')for x in args[:-1]]+['<input>'],'runs':rs})
 run('zstd','libzstd.so.1.5.7',upstream=True)
 run('libz','libz.so.1.3.2',require_same=True)
 run('bash','bash',require_same=True)
 run('obsolete','obsolete',upstream=True)
 run('trailer','trailer')
 for f in ['bad-type','other-machine','bad-version','occupied-gap']:
  run(f,f,require_same=True)
 run('no-clobber','libzstd.so.1.5.7',['--no-clobber-old-sections'],require_same=True)
 run('empty','libzstd.so.1.5.7',text='',require_same=True)
 run('larger-fit','libzstd.so.1.5.7',text='x'*8192)
 run('too-large','libzstd.so.1.5.7',text='x'*65536,require_same=True)
 run('old-success-bad-dest','libz.so.1.3.2',require_same=True,bad_dest=True)
 run('new-success-bad-dest','libzstd.so.1.5.7',bad_dest=True)
 assert results[0]['runs']['candidate']['exit']==0
 assert results[3]['runs']['candidate']['obsoleteNullOccurrences']==results[3]['runs']['upstream']['obsoleteNullOccurrences']==0
 assert (S/'trailer.candidate').read_bytes().endswith(b'opaque-package-trailer\0\x00\xff')
 subprocess.run([sys.executable,"-c","import ctypes,os,sys\nfrom pathlib import Path\nfor name in ['zstd','obsolete']:\n so=ctypes.CDLL(str(Path(sys.argv[1])/(name+'.candidate')),mode=os.RTLD_NOW|os.RTLD_LOCAL)\n assert so.ZSTD_versionNumber()==10507\n inp=b'ordinary package relocation'*17;out=ctypes.create_string_buffer(2048);n=so.ZSTD_compress(out,2048,inp,len(inp),3);data=ctypes.create_string_buffer(len(inp))\n assert so.ZSTD_decompress(data,len(data),out,n)==len(inp)and data.raw==inp\nso=ctypes.CDLL(str(Path(sys.argv[1])/'libz.candidate'),mode=os.RTLD_NOW|os.RTLD_LOCAL);so.zlibVersion.restype=ctypes.c_char_p\nassert so.zlibVersion()==b'1.3.2'and so.crc32(0,b'123456789',9)&0xffffffff==0xcbf43926\n",str(S)],check=True)
 payload={'candidateSource':'779d9fe0b','nativeSHA':sha(new.read_bytes()),'baselineSHA':sha(old.read_bytes()),'cases':results,'calls':'ZSTD10507 original and obsolete-prefix copies compression round trip; zlib1.3.2 CRC32'}
 if a.record:a.record.write_text(json.dumps(payload,indent=2)+'\n')
 def semantic(v):
  if isinstance(v,dict):return {k:semantic(x)for k,x in v.items()if k!='seconds'}
  if isinstance(v,(list,tuple)):return [semantic(x)for x in v]
  if isinstance(v,str):return v.replace(str(S),'<stage>')
  return v
 expected=json.loads((HERE/'focused.json').read_text())
 for c in expected['cases']:c['args']=[x.replace('/tmp/patchelf-force-pool-9xi8hyrk','<stage>')for x in c['args']]
 assert semantic(payload)==semantic(expected)
 print('15 literal controls PASS; prior-success/error equivalence + real zstd/libz calls')
