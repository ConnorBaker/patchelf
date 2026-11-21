from pathlib import Path
import hashlib,json,sys,tempfile,struct,subprocess
from variants import fixtures
from alias import versionAlias
d=Path(sys.argv[1]).resolve();h=lambda b:hashlib.sha256(b).hexdigest()
b=(d/'inputs-mips/cached').read_bytes();cases=fixtures(b)
extra={'version-alias':versionAlias(b),'cache-free-original':(d/'inputs-mips/source').read_bytes()}
for kind in (4,9):
 a=bytearray(cases['erased-empty-'+str(kind)]);sh=struct.unpack_from('<I',a,32)[0];count=struct.unpack_from('<H',a,48)[0]
 i,=[sh+40*j for j in range(count) if struct.unpack_from('<I',a,sh+40*j+4)[0]==kind and struct.unpack_from('<I',a,sh+40*j+28)[0]==40]
 data=(len(a)+3)&~3;stride=(12 if kind==4 else 8);struct.pack_into('<II',a,i+16,data,stride); a.extend(bytes(data-len(a))+bytes(stride));extra['nonempty-'+str(kind)]=a
with tempfile.TemporaryDirectory() as td:
 w=Path(td);src=w/'source';dest=w/'dest';r={}
 for name,b in extra.items():
  src.write_bytes(b);row=r[name]={'source':h(b)}
  for ed in ('candidate','previous'):
   options=['--print-needed','--remove-needed','libfoo.so'];dest.write_bytes(b'SENTINEL');dest.chmod(0o640)
   p=subprocess.run([d/ed,*options,'--output',dest,src],capture_output=True);out=dest.read_bytes()
   row[ed]=[p.returncode,h(out),p.stdout.decode(),p.stderr.decode(),dest.stat().st_mode&0o777]
   assert src.read_bytes()==b and p.stdout==b'libfoo.so\nlibc.so.6\n' and row[ed][-1]==0o640
   if name!='cache-free-original':assert p.returncode==1 and out==b'SENTINEL'
   else:assert p.returncode==0
 assert r['cache-free-original']['candidate']==r['cache-free-original']['previous']
 expected=json.loads((d/'packet/alias-expected.json').read_bytes());assert r['version-alias']['source']==expected['sourceSHA'] and r['version-alias']['candidate'][3]==expected['stderr']
 (d/'edges.json').write_text(json.dumps(r,sort_keys=True,indent=2))
