from pathlib import Path
import runpy,sys,struct,subprocess as sp,tempfile,json,hashlib
T,G,P,test=map(Path,sys.argv[1:]);E=runpy.run_path(str(G))['roles'](test);N=runpy.run_path(str(P));code=test.read_text().split("probe=r'''")[1].split("'''")[0]
files={}
with tempfile.TemporaryDirectory(prefix='patchelf-bare-reader-') as temp:
 for label,src in [('old',T/'missaddr.src'),('set',T/'ordinary/new/missaddr.src-False'),('force',T/'ordinary/new/missaddr.src-True')]:
  b=src.read_bytes();f=Path(temp)/label;f.write_bytes(b);f.chmod(0o755);e=E(b);d=e.ph[e.which(2)];z=next(i+16 for i in range(0,d[5],16) if struct.unpack_from('<Q',b,d[2]+i)[0]==0)
  # Observe the source's complete declared inactive runtime DYNAMIC interval at its original VA.
  if label=='old':lo=d[3]+z;n=d[5]-z
  result={m:hashlib.sha256(N[m](f,lo,n)).hexdigest() for m in ['linux','glibc']}
  result.update(live=json.loads(sp.check_output([sys.executable,'-IS','-c',code,f],text=True)),offset=e.ph[e.which(42)][2],file=e.payload(42).hex(),sha=hashlib.sha256(b).hexdigest(),n=n)
  files[label]=result
 assert all(files[m][k]==files['old'][k] for m in ['set','force'] for k in ['linux','glibc','file'])
 assert [files[m]['live'][0] for m in files]==[47]*3
(T/'live.json').write_text(json.dumps(files,indent=2))
# Same unmapped generic program read now starts at the original DYNAMIC head and overlaps the relocated DT_STRTAB.
b=bytearray((T/'missaddr.src').read_bytes());e=E(b);h=e.ph[e.which(2)];j=e.which(42);record=e.po+56*j;extent=67245-h[2]
for delta,v in [(8,h[2]),(32,extent),(40,extent)]:struct.pack_into('<Q',b,record+delta,v)
(T/'cross.src').write_bytes(b)
