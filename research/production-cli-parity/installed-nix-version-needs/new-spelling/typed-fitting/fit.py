import hashlib,json,os,struct,sys,shutil,subprocess
from pathlib import Path
w=Path(sys.argv[1]); old=json.load(open(Path(__file__).with_name('sources.json')))
h=lambda s:hashlib.sha256(s).hexdigest()
for key,x in old.items():
 p=w/key;p.mkdir();(p/'providers').mkdir();src=Path(x['path']);dep=Path(x['provider']);(p/'providers'/dep.name).symlink_to(dep)
 b=src.read_bytes(); ss=[struct.unpack_from('<II4QII2Q',b,i) for i in range(struct.unpack_from('<Q',b,40)[0],len(b)-63,64)][:struct.unpack_from('<H',b,60)[0]]
 dyn,=[s for s in ss if s[1]==6];pool=ss[dyn[6]]; rows=[struct.unpack_from('<QQ',b,i) for i in range(dyn[4],dyn[4]+dyn[5],16)];idx,=[v for k,v in rows if k==29]
 path=x['declared']['path'].encode();text=path.replace(str(dep.parent).encode(),b'$ORIGIN/providers');lo=pool[4]+idx
 assert b[lo:lo+len(path)+1]==path+b'\0' and len(text)<len(path)
 (p/'request').write_bytes(text);(p/'source').symlink_to(src);out=p/src.name
 oldspan=b[lo:lo+len(path)+1];newspan=text+b'\0'+b'X'*(len(path)-len(text)-1)+b'\0'
 out.write_bytes(b[:lo]+newspan+b[lo+len(oldspan):]);out.chmod(0o755)
 req=text.decode();pub=p/'normal';tool=sys.argv[2];cmd=subprocess.run([tool,'--set-rpath',req,'--output',pub,src],capture_output=True)
 result=dict(file=src.name,source_sha=h(b),fit_sha=h(out.read_bytes()),normal_sha=h(pub.read_bytes()),normalbytes=pub.stat().st_size,originalbytes=len(b),oldlen=len(path),newlen=len(text),pool=pool[4:6],index=idx,lo=lo,changed=sum(c!=d for c,d in zip(oldspan,newspan)),public=cmd.returncode,prints=subprocess.run([tool,'--print-rpath',out],capture_output=True).stdout.rstrip().decode()==req)
 print(key,result)
 (p/'coordinates.json').write_text(json.dumps(result,indent=2))
