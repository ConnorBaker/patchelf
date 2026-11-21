from pathlib import Path
import argparse,hashlib,json,os,struct,subprocess as sp,tempfile,shutil
p=argparse.ArgumentParser();p.add_argument('data',type=Path);p.add_argument('series',type=Path);p.add_argument('qemu',type=Path);p.add_argument('ld',type=Path);p.add_argument('libc',type=Path);a=p.parse_args();out={}
with tempfile.TemporaryDirectory() as tmp:
 t=Path(tmp);libs=t/'libs';libs.mkdir()
 for so in ['libfoo.so','libbar.so']: shutil.copyfile(a.data/so,libs/so)
 shutil.copyfile(a.libc,libs/'libc.so.6')
 for file in sorted(a.series.glob('*.[1-8]')):
  pkg,j=file.name.rsplit('.',1);j=int(j);raw=file.read_bytes();m=t/'relocated';m.write_bytes(raw)
  names=' '.join(reversed((['libfoo.so','libbar.so']*4)[:j]))+' libc.so.6'
  o=struct.unpack_from('<I',raw,28)[0];stride,n=struct.unpack_from('<HH',raw,42)
  rows=[struct.unpack_from('<8I',raw,o+i*stride) for i in range(n)]
  loads=[r for r in rows if r[0]==1];assert all(r[4]<=r[5] and r[1]+r[4]<=len(raw) and r[2]+r[5]<=2**32 and (r[7]<2 or r[7]&(r[7]-1)==0 and r[1]%r[7]==r[2]%r[7]) for r in loads)
  results=[]
  for eager in [False,True]:
   env={'LC_ALL':'C','PATH':'/usr/bin:/bin'}|({'LD_BIND_NOW':'1'} if eager else {})
   for missing in ['', 'libfoo.so','libbar.so']:
    if missing:(libs/missing).rename(t/missing)
    r=sp.run([a.qemu,a.ld,'--inhibit-cache','--library-path',libs,m],capture_output=True,text=True,env=env)
    if missing:
     (t/missing).rename(libs/missing)
     assert r.returncode==127 and missing in r.stderr,(file.name,missing,r.returncode,r.stdout,r.stderr)
    else:assert r.returncode==0 and r.stdout==(f'_DYNAMIC {names}\nPT_DYNAMIC {names}\n' if pkg.startswith('add') else 'Hello World\n'),(file.name,r)
    results.append([eager,missing,r.returncode,r.stdout])
  out[file.name]=[len(raw),hashlib.sha256(raw).hexdigest(),loads,results]
print(json.dumps(out,sort_keys=True,separators=(',',':')))
