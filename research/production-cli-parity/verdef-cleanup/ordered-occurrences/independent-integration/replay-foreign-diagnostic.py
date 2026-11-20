import pathlib,struct,hashlib,json,subprocess,argparse
p=argparse.ArgumentParser()
for name in ("input","old","candidate","out"): p.add_argument("--"+name,type=pathlib.Path,required=True)
a=p.parse_args()
s=a.out.resolve();s.mkdir(parents=True,exist_ok=False)
source=a.input.resolve()
b=source.read_bytes();assert hashlib.sha256(b).hexdigest()=='c61e551c92d4657feb67a556fe1f9c74593702b174b695c41ca11de225709bd3';out=bytearray(b)
def convert(at,fmt):
 n=struct.calcsize('<'+fmt);out[at:at+n]=struct.pack('>'+fmt,*struct.unpack_from('<'+fmt,b,at))
h=struct.unpack_from('<HHIQQQIHHHHHH',b,16);phoff,shoff=h[4:6];phents,phnum,shents,shnum=h[8:12]
convert(16,'HHIQQQIHHHHHH');out[5]=2
for i in range(phnum):convert(phoff+i*phents,'IIQQQQQQ')
for i in range(shnum):
 at=shoff+i*shents;row=struct.unpack_from('<IIQQQQIIQQ',b,at);convert(at,'IIQQQQIIQQ')
 kind,off,size=row[1],row[4],row[5]
 if kind==6:
  for p in range(off,off+size,16):convert(p,'QQ')
 if kind==0x6ffffffd:
  p=off
  for _ in range(row[7]):
   version,flags,index,cnt,hash_,aux,nxt=struct.unpack_from('<HHHHIII',b,p);convert(p,'HHHHIII');auxpos=p+aux
   for j in range(cnt):
    if auxpos+8>off+size:break
    name,delta=struct.unpack_from('<II',b,auxpos);convert(auxpos,'II');auxpos+=delta
   if not nxt:break
   p+=nxt
p=s/'big-endian-compound-invalid.so';p.write_bytes(out)
report={'source_sha256':hashlib.sha256(b).hexdigest(),'converted_sha256':hashlib.sha256(out).hexdigest(),'conversion':'ELF64 header/PHT/SHT/DYNAMIC/VERDEF scalar endian conversion; payload unchanged; no native execution','results':{}}
for label,binary in [('original',str(a.old)),('ordered',str(a.candidate))]:
 dest=s/(label+'-big-endian-output.so');assert not dest.exists();r=subprocess.run([binary,'--set-rpath','/new','--output',str(dest),str(p)],capture_output=True)
 report['results'][label]={'binary_sha256':hashlib.sha256(pathlib.Path(binary).read_bytes()).hexdigest(),'exit':r.returncode,'stdout':r.stdout.decode(),'stderr':r.stderr.decode(),'output_exists':dest.exists()}
assert p.read_bytes()==out
(s/'big-endian-diagnostic.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
