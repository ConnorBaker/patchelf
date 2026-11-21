from pathlib import Path
import struct,subprocess as sp,json,hashlib,os,time
import argparse
ap=argparse.ArgumentParser(description="Compare real normal flag handling for counted path operands, including failure.")
for k in ("out","old","new","small","large"):
 ap.add_argument("--"+k,type=Path,required=True)
ap.add_argument("--cpu",type=int)
args=ap.parse_args()
d=args.out.resolve();d.mkdir();small=args.small.resolve();big=args.large.resolve();a=args.old.resolve();b=args.new.resolve()
(d/'cache.request').write_bytes(b'.\x00Y');(d/'cli-large.req').write_bytes(b'.\x00Y')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
src=small.read_bytes();e=struct.unpack_from('<16sHHIQQQIHHHHHH',src);assert e[0][:6]==b'\x7fELF\x02\x01'
for i in range(e[-2]):
 row=struct.unpack_from('<IIQQQQIIQQ',src,e[6]+i*e[-3])
 if row[1]==11:
  pos=row[4]+row[-1];assert pos+4<=row[4]+row[5];break
else:raise RuntimeError('no DYNSYM')
marked=bytearray(src);struct.pack_into('<I',marked,pos,0xffffffff)
bad=d/'invalid-object-name.so';bad.write_bytes(marked)
cases=[('smallPrint',small,d/'cache.request',True,False),('largePrint',big,d/'cli-large.req',True,False),('smallPlain',small,d/'cache.request',False,False),('invalidName',bad,d/'cache.request',True,True)]
results=[]
for label,s,q,printFlag,negative in cases:
 reference=None
 for name,x in [('old',a),('new',b),('new',b),('old',a)]:
  dest=d/'bench.out';dest.write_bytes(b'PREEXISTING OUTPUT');before=sha(s)
  argv=[str(x)]+(['--print-rpath'] if printFlag else [])+['--set-rpath','@'+str(q),'--output',str(dest),str(s)]
  t=d/'time.native';result=sp.run(['/usr/bin/time','-q','-f','%e %U %S %M','-o',str(t),*(['taskset','-c',str(args.cpu)] if args.cpu is not None else []),*argv],capture_output=True)
  timing=t.read_text().split();after=sha(s);assert after==before
  answer=result.returncode,result.stdout,result.stderr,sha(dest)
  if reference is None:reference=answer
  assert answer==reference,(label,name,answer,reference)
  if negative:assert answer[0]!=0 and dest.read_bytes()==b'PREEXISTING OUTPUT',answer
  else:assert answer[0]==0,answer
  results.append(dict(case=label,exe=name,source=before,request=sha(q),rc=answer[0],stdout=answer[1].decode('utf8','backslashreplace'),stderr=answer[2].decode('utf8','backslashreplace'),output=answer[3],wall=float(timing[0]),user=float(timing[1]),system=float(timing[2]),peak_rss_kib=int(timing[3])))
  (d/'native-control.json').write_text(json.dumps(results,indent=2)+'\n')
 print(label,reference[0],reference[3],flush=True)
