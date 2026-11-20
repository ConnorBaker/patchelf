"""Compare the one changed compound fixture; supply source, old/new outputs, C++ and fresh directory."""
from pathlib import Path
import hashlib,json,struct,subprocess,sys
source,old,new,oracle,work=map(Path,sys.argv[1:]);work.mkdir()
sha=lambda data:hashlib.sha256(data).hexdigest()
record={'reference_sha256':sha(oracle.read_bytes()),'calls':[],'files':{}}
for mode,args in [('write',['--set-rpath','B']),('print-set',['--print-rpath','--set-rpath','B'])]:
 out=work/mode;argv=[oracle,*args,'--output',out,source];p=subprocess.run(argv,capture_output=True)
 record['calls'].append(dict(argv=list(map(str,argv)),exit=p.returncode,stdout_hex=p.stdout.hex(),stderr_hex=p.stderr.hex()))
 assert p.returncode==0
files={'source':source,'5abd':old,'d18':new,'upstream':work/'write','upstream-print-set':work/'print-set'}
original=source.read_bytes()
for name,p in files.items():
 data=p.read_bytes();assert data[:6]==b'\x7fELF\x02\x01'
 ph=struct.unpack_from('<Q',data,32)[0];ps,pn=struct.unpack_from('<HH',data,54)
 sh=struct.unpack_from('<Q',data,40)[0];ss,sn=struct.unpack_from('<HH',data,58)
 progs=[struct.unpack_from('<IIQQQQQQ',data,ph+i*ps)for i in range(pn)]
 sects=[struct.unpack_from('<IIQQQQIIQQ',data,sh+i*ss)for i in range(sn)]
 def rows(start,width):
  result=[]
  for at in range(start,start+width-15,16):
   tag,value=struct.unpack_from('<QQ',data,at);result.append([tag,value])
   if tag==0:break
  return result
 q=subprocess.run([oracle,'--print-rpath',p],capture_output=True)
 record['files'][name]=dict(sha256=sha(data),size=len(data),changed_positions_from_original=[i for i,(x,y)in enumerate(zip(original,data))if x!=y],SHT_dynamic=[[r[3],r[4],r[5],rows(r[4],r[5])]for r in sects if r[1]==6],PHT_dynamic=[[r[3],r[2],r[5],rows(r[2],r[5])]for r in progs if r[0]==2],print_rpath=dict(exit=q.returncode,stdout_hex=q.stdout.hex(),stderr_hex=q.stderr.hex()))
assert new.read_bytes()==(work/'write').read_bytes()==(work/'print-set').read_bytes()
(work/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print(sha(new.read_bytes()))
