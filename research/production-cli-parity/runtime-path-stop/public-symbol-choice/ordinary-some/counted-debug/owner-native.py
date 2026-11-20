from pathlib import Path
import json, struct, subprocess, sys, importlib.util, hashlib
editor, package, source, operand, app, dataref, out = map(Path, sys.argv[1:])
out.mkdir()
spec=importlib.util.spec_from_file_location("owners",package/"owners.py"); owners=importlib.util.module_from_spec(spec);spec.loader.exec_module(owners)
subprocess.run([sys.executable,package/"owner-controls.py",source,out/"inputs"],check=True)
def extras(file):
 b=file.read_bytes()
 off,=struct.unpack_from("<Q",b,40);step,n=struct.unpack_from("<HH",b,58)
 rows=[struct.unpack_from("<II4QII2Q",b,off+i*step) for i in range(n)]
 pool=rows[next(r for r in rows if r[1]==6)[6]]
 absolute=[list(s) for row in rows if row[1] in [2,11] for s in struct.iter_unpack('<IBBHQQ',b[row[4]:row[4]+row[5]]) if s[3]==0xfff1]
 return [pool[4],pool[3],pool[8]],absolute
receipt=[]
for src in [*sorted((out/'inputs').glob('*.so')),dataref]:
 for force in [False,True]:
  a=owners.observe(src); f,absolute=extras(src)
  before=src.read_bytes(); dst=out/(src.stem+('-force' if force else '-run')+'.so');again=dst.with_suffix('.again')
  args=[editor,*(['--force-rpath'] if force else []),'--set-rpath','@'+str(operand),'--output']
  for orig, emitted in [(src,dst),(dst,again)]:
   subprocess.run([*args,emitted,orig],check=True,capture_output=True)
  b=owners.observe(dst);g,nabs=extras(dst); assert src.read_bytes()==before and again.read_bytes()==dst.read_bytes()
  assert a['pool_owners']==b['pool_owners'] and absolute==nabs and f[2]==g[2]
  assert not (g[0]%max(1,g[2]) or g[1]%max(1,g[2]))
  actual=None
  if src==dataref:
   actual=[subprocess.check_output([app,x]).decode().strip() for x in [src,dst,again]]
   assert actual==['7 105']*3,actual
  receipt.append(dict(source=src.name,force=force,before=f,after=g,poolOwners=b['pool_owners'],absolute=absolute,sha256=b['sha256'],dlsym=actual,repeat=True))
(out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
