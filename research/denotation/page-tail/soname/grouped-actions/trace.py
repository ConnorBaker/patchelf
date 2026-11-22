from pathlib import Path
import sys,struct,json,hashlib,subprocess,os
w=Path(sys.argv[1]);editor=Path(sys.argv[2]);tag=sys.argv[3];records=[]
name='Z'*68;path='$ORIGIN/../lib/long-directory-name';sentinel=b'preserve published destination'
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
source=w/'source'; data=bytearray(source.read_bytes()); pos=0x198
assert struct.unpack_from('<Q',data,pos)[0]==14 and struct.unpack_from('<Q',data,pos+16)[0]==16 and struct.unpack_from('<Q',data,pos+48)[0]==4
struct.pack_into('<QQ',data,pos+16,1,struct.unpack_from('<Q',data,pos+8)[0]);struct.pack_into('<QQ',data,pos+48,1,0xffffff)
(w/'needed-bad-second').write_bytes(data)
cases=[
('abi-before', 'source',['--print-needed','--set-soname',name,'--print-soname','--set-os-abi','no-such-abi','--print-os-abi']),
('abi-success','source',['--print-needed','--set-soname',name,'--print-soname','--set-os-abi','Linux','--print-os-abi','--print-rpath']),
('abi-permuted','source',['--set-os-abi','Linux','--print-os-abi','--print-soname','--print-rpath','--set-soname',name,'--print-needed']),
('path-success','source',['--print-needed','--set-rpath',path,'--print-rpath','--set-os-abi','Linux','--print-os-abi']),
('only-needed','needed-bad-second',['--print-needed']),
('bad-later','needed-bad-second',['--print-os-abi','--print-soname','--set-soname',name,'--print-rpath','--print-needed']),
('duplicate','duplicates/duplicate',['--print-needed','--set-soname',name,'--print-soname','--print-rpath']),
('duplicate-fail-destination','duplicates/duplicate',['--print-needed','--set-soname',name,'--print-soname','--print-rpath']),
('bad-first-soname','duplicates/bad-first',['--print-os-abi','--print-soname','--set-soname',name,'--print-needed']),
('full-stdout','source',['--print-os-abi','--print-soname','--set-soname',name,'--print-needed'])]
for n,fn,args in cases:
 src=w/fn;h=sha(src);target=w/(tag+'-'+n)
 if n=='duplicate-fail-destination':target.mkdir(exist_ok=True)
 else:target.write_bytes(sentinel);target.chmod(0o755)
 with open('/dev/full','wb') as f:
  proc=subprocess.run([editor,*args,'--output',target,src],stdout=f if n=='full-stdout' else subprocess.PIPE,stderr=subprocess.PIPE,timeout=20)
 row={'case':n,'source':h,'args':args,'exit':proc.returncode,'stdout':None if proc.stdout is None else proc.stdout.decode(errors='replace'),'stderr':proc.stderr.decode(errors='replace').replace(str(w),'WORK'),'destination':sha(target) if target.is_file() else 'directory'}
 if target.is_file() and target.read_bytes()!=sentinel:
  row['actualABI']=target.read_bytes()[7];row['print-soname']=subprocess.run([w/'editor','--print-soname',target],capture_output=True).stdout.decode();row['print-rpath']=subprocess.run([w/'editor','--print-rpath',target],capture_output=True).stdout.decode()
  if fn=='source':
   row['linux']=subprocess.run([target],capture_output=True).returncode;row['dlopen']=subprocess.run([sys.executable,'-IS','-c','import ctypes,sys; print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),"sampled").value)',target],capture_output=True).stdout.decode()
 assert sha(src)==h
 records.append(row);print(n,proc.returncode,repr(row['stdout']),row['stderr'][:100],row.get('linux'),flush=True)
(w/(tag+'.json')).write_text(json.dumps(records,indent=2)+'\n')
