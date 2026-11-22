import sys,struct,tempfile,json,gzip,hashlib,subprocess,os
from pathlib import Path
sys.path.insert(0,sys.argv[1])
from replay import run,ROOT,SOURCE,rows,layout
d=Path.cwd(); k=sys.argv[2]; exe=d/(k+'-run')
with tempfile.TemporaryDirectory() as t:
 w=Path(t); r=run(exe,w); first={}
 for key,rec in json.loads((ROOT.parent.parent/'first-failures.json').read_text()).items():
  f=w/'source';f.write_bytes(gzip.decompress((ROOT.parent.parent/(key+'.elf.gz')).read_bytes()))
  out=w/'first';out.write_bytes(b'SENT'); p=subprocess.run([exe,*rec['argv'][:-3],'--output',out,f],capture_output=True)
  first[key]=[p.returncode,hashlib.sha256(out.read_bytes()).hexdigest(),p.stdout.decode(),p.stderr.decode().replace(t,'$TMP')]
 z=bytearray(gzip.decompress(SOURCE.read_bytes()));struct.pack_into('<Q',z,65016,126)
 f=w/'alias';f.write_bytes(z);out=w/'raw'
 p=subprocess.run([Path(sys.argv[3])/'lean','--run',ROOT/'Final.lean',f,out],capture_output=True,env=dict(os.environ,LEAN_PATH=str(d/k)))
 assert p.returncode==0,(p.stderr,p.stdout)
 (d/(k+'.results.json')).write_text(json.dumps([r,first,p.stdout.decode(),hashlib.sha256(out.read_bytes()).hexdigest()],indent=2))
