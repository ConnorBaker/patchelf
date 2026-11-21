from pathlib import Path
import struct,subprocess,tempfile,json,sys,hashlib
from indexed import image
d=Path(sys.argv[1]);v=[];h=lambda b:hashlib.sha256(b).hexdigest()
for n in ['free.elf.shared','provider.elf.prepared.shared']:
 data=(d/'new-inputs'/n).read_bytes();r=image(data)['linked'];c,k,i,s=next(row for row in r['rows'] if row[1] in (0x6ffffefc,0x7ffffffd))
 for label,tag,index in [('FILTER',0x7fffffff,i),('DEPAUDIT',0x6ffffefb,i),('CONFIG',0x6ffffefa,i),('outside',k,r['size']),('last-null',k,r['size']-1)]:
  b=bytearray(data);struct.pack_into('<II',b,c,tag,index)
  for force in [False,True]:
   with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp);src=p/'in';out=p/'out';src.write_bytes(b);out.write_bytes(b'sentinel');out.chmod(0o640);req='$ORIGIN/libss' if n.startswith('provider') else '/nonexistent:$ORIGIN/libs'
    cmd=[d/'candidate',*(['--force-rpath'] if force else []),'--set-rpath',req,'--output',out,src]
    a=subprocess.run(cmd,capture_output=True);after=out.read_bytes();o=dict(source=n,variant=label,force=force,input=h(b),output=h(after),status=a.returncode,error=a.stderr.decode(),sentinel=after==b'sentinel',mode=oct(out.stat().st_mode&511))
    if label!='last-null':assert a.returncode and o['sentinel'] and o['mode']=='0o640',o
    else:
     assert a.returncode==0 and not o['sentinel'];o['observed']=next(x for x in image(after)['linked']['rows'] if x[1]==k);assert o['observed'][3]==''
    v.append(o)
(d/'rejections.json').write_text(json.dumps(v,indent=2)+'\n')
