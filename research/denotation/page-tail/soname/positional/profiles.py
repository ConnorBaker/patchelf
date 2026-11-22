from pathlib import Path
import subprocess,sys,hashlib,json,os,struct
w=Path(sys.argv[1]).resolve();bin=w/'old';src=w/'duplicate';(w/'request').write_bytes(b'  libresponse.so \t\n')
elf=bytearray(src.read_bytes());struct.pack_into('<H',elf,16,2);exe=w/'ET_EXEC';exe.write_bytes(elf)
(w/'damaged').write_bytes(b'not ELF'); rows=[]
queries=[
('pos-at',['set-soname','-o','DEST','@request','duplicate']),('flag-at',['--set-soname','@request','--output','DEST','duplicate']),
('pos-numeric',['set-os-abi','-o','DEST','42','duplicate']),('flag-numeric',['--set-os-abi','42','--output','DEST','duplicate']),
('pos-gnu',['set-os-abi','-o','DEST','GNU','duplicate']),('flag-gnu',['--set-os-abi','GNU','--output','DEST','duplicate']),
('pos-missing',['set-soname','-o','DEST','new','MISSING']),('flag-missing',['--set-soname','new','--output','DEST','MISSING']),
('pos-parse',['set-soname','-o','DEST','new','damaged']),('flag-parse',['--set-soname','new','--output','DEST','damaged']),
('pos-type',['set-soname','-o','DEST','new','ET_EXEC']),('flags-type',['--set-soname','new','--output','DEST','ET_EXEC']),
('pos-beforewrite',['set-soname','-o','.','new','duplicate']),('flag-beforewrite',['--set-soname','new','--output','.','duplicate']),
('pos-no-validate',['set-soname','--no-validate','-o','DEST','new','duplicate']),('flag-no-validate',['--no-validate','--set-soname','new','--output','DEST','duplicate'])]
for name,args in queries:
 dest=w/('dest-'+name);dest.unlink(missing_ok=True);argv=[str(dest) if x=='DEST' else x for x in args];p=subprocess.run([bin,*argv],cwd=w,capture_output=True)
 r=dict(case=name,arguments=args,rc=p.returncode,stdout=p.stdout.decode(errors='replace'),stderr=p.stderr.decode(errors='replace').replace(str(w),'WORK'))
 if dest.is_file():
  b=dest.read_bytes();r['sha']=hashlib.sha256(b).hexdigest();r['mode']=oct(dest.stat().st_mode&511);r['abi']=b[7];r['soname']=subprocess.run([bin,'--print-soname',dest],capture_output=True).stdout.hex();r['validate']=subprocess.run([bin,'validate',dest],capture_output=True).returncode
 rows.append(r);print(name,p.returncode,r.get('mode'),r.get('soname'),r['stderr'][:45])
(w/'profiles.json').write_text(json.dumps(rows,indent=2))
