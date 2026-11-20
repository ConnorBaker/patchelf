"""Change only original runtime STRSZ and the covering LOAD extent to cross the spelling policy limit."""
from pathlib import Path
import subprocess,struct,os,json,sys,hashlib
editor,src,operand,reader,deps,out=map(Path,sys.argv[1:]);out.mkdir()
env=dict(os.environ,LD_LIBRARY_PATH=str(deps));r=[]
for length in [511,512,513,514]:
 b=bytearray(src.read_bytes());ph=struct.unpack_from('<Q',b,32)[0];struct.pack_into('<QQ',b,ph+32,0x300+length,0x300+length)
 struct.pack_into('<Q',b,0xff10+4*16+8,length)
 orig=out/f'source-{length}.so';orig.write_bytes(b)
 for norm,tag in [('run',29),('force',15)]:
  wit=out/f'witness-{length}-{norm}.so';c=bytearray(b);struct.pack_into('<QQ',c,0xff10+8*16,tag,38);wit.write_bytes(c)
  dst=out/f'published-{length}-{norm}.so';dst.write_bytes(b'SENTINEL')
  cmd=subprocess.run([editor,*(['--force-rpath'] if tag==15 else []),'--set-rpath','@'+str(operand),'--output',dst,orig],capture_output=True)
  get=lambda p:subprocess.check_output([reader,p],env=env).decode().strip()
  r.append(dict(length=length,mode=norm,original=get(orig),witness=get(wit),witnessHash=hashlib.sha256(c).hexdigest(),status=cmd.returncode,error=cmd.stderr.decode(),published=get(dst) if not cmd.returncode else None,exact=dst.read_bytes()==c,untouched=dst.read_bytes()==b'SENTINEL'))
(out/'results.json').write_text(json.dumps(r,indent=2)+'\n');print([(x['length'],x['mode'],x['status'],x['published'],x['exact']) for x in r])
