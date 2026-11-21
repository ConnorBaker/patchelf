import gzip,hashlib,itertools,json,sys
from pathlib import Path
d=Path(sys.argv[1]);matrix=json.loads((d/'matrix.json').read_text())['commands'];result={}
for group,folder in [('f664','oldinputs'),('candidate','inputs')]:
 for name,text,linux,force in itertools.product(['versioned','absent.so','libconsumer.so'],['.','$ORIGIN/libs'],[False,True],[False,True]):
  p=d/folder/(name+f'.{3 if linux else 0}.{15 if force else 29}.{len(text)}');k=':'.join([name,text,str(linux),str(force),group]);admit=name=='versioned' or (group=='candidate' and name=='absent.so');assert p.exists()==admit,(group,name)
  b=hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None
  if admit:assert matrix[k][1]==b
  result[k]=b
(d/'direct-outputs.json.gz').write_bytes(gzip.compress(json.dumps(result,sort_keys=True,indent=2).encode(),mtime=0))
