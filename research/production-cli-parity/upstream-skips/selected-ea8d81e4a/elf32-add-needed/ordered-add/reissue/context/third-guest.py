from pathlib import Path
import argparse,hashlib,json,os,struct,subprocess as sp,tempfile,shutil
p=argparse.ArgumentParser();p.add_argument('data',type=Path);p.add_argument('qemu',type=Path);p.add_argument('ld',type=Path);p.add_argument('libc',type=Path);a=p.parse_args();data=a.data.resolve()
def headers(b):
 o=struct.unpack_from('<I',b,28)[0];es,n=struct.unpack_from('<HH',b,42);ph=[struct.unpack_from('<8I',b,o+i*es) for i in range(n)]
 return [[r[1],r[2],r[4],r[5],r[6],r[7]] for r in ph if r[0]==1]
report={}
with tempfile.TemporaryDirectory() as t:
 t=Path(t);libs=t/'lib';libs.mkdir(); shutil.copyfile(a.libc,libs/'libc.so.6')
 for so in ['libfoo.so','libbar.so']:shutil.copyfile(data/so,libs/so)
 for n in ['ordinary','large','add-needed-anchor','add-needed-anchor-stripped']:
  for suf in ['', '.first','.first.libbar.so','.first.libfoo.so','.first.libbar.so.third']:
   f=data/(n+suf)
   if not f.is_file():continue
   moved=t/'pkg';shutil.copyfile(f,moved);raw=moved.read_bytes();loads=headers(raw)
   assert all(fs<=ms and off+fs<=len(raw) and va+ms<=2**32 and (al<2 or (al&(al-1)==0 and va%al==off%al)) for off,va,fs,ms,flags,al in loads)
   results=[]
   for mode in ['lazy','eager']:
    env={'LC_ALL':'C','PATH':'/usr/bin:/bin'}
    if mode=='eager':env['LD_BIND_NOW']='1'
    r=sp.run([a.qemu,a.ld,'--inhibit-cache','--library-path',libs,moved],capture_output=True,text=True,env=env)
    sequence={'':'libc.so.6','.first':'libfoo.so libc.so.6','.first.libfoo.so':'libfoo.so libfoo.so libc.so.6','.first.libbar.so':'libbar.so libfoo.so libc.so.6','.first.libbar.so.third':'libfoo.so libbar.so libfoo.so libc.so.6'}[suf]
    expect=f'_DYNAMIC {sequence}\nPT_DYNAMIC {sequence}\n' if n.startswith('add-') else 'Hello World\n'
    assert r.returncode==0 and r.stdout==expect,(n,suf,r)
    results.append([mode,r.returncode,r.stdout])
   report[n+suf]=dict(sha=hashlib.sha256(raw).hexdigest(),loads=loads,guest=results)
print(json.dumps(report,sort_keys=True,indent=2))
