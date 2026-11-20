from pathlib import Path
import subprocess,sys,struct,hashlib
out,repo=map(Path,sys.argv[1:]);data=subprocess.check_output(['git','-C',repo,'cat-file','blob','82ff1c235979f17e21bdd211875d969675a51a4f'])
assert hashlib.sha256(data).hexdigest()=='3f5d7fd71ea1e6773abda8364c47a3d81629e0593310fb84d2e5596a8927ef25'
sh=struct.unpack_from('<Q',data,40)[0]+2*64
for tag,fl,link in [('count',2,4),('flagged',66,4),('wrong-kind',2,3)]:
 b=bytearray(data);pos=len(b);b+=b'\0'*(-pos%8);pos=len(b)
 for i in range(39):
  b+=struct.pack('<HHIII',1,1,1,16,32 if i<38 else 0)+struct.pack('<IHHII',0,0,2,1,0)
 struct.pack_into('<Q',b,sh+8,fl);struct.pack_into('<QQII',b,sh+24,pos,32*39,link,39)
 (out/tag).write_bytes(b)
