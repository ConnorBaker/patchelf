import hashlib,json,os,subprocess,struct
from pathlib import Path
p=Path('masks')
def U(b,i):return struct.unpack_from('<I',b,i)[0]
def s32(b,i,x):struct.pack_into('<I',b,i,x)
def mapped(b,va):
 for i in reversed(range(struct.unpack_from('<H',b,44)[0])):
  t,off,addr,_,n,ms,flags,align=struct.unpack_from('<8I',b,U(b,28)+32*i)
  if t==1 and n and (addr&~4095)<=va<(addr+n+4095)&~4095:return (off&~4095)+va-(addr&~4095)
 raise ValueError(va)
seed=bytearray(Path('both-b').read_bytes())
rows={U(seed,j):j+4 for j in range(0x6f54,0x6fe4,8)}
p.joinpath('text').write_bytes(b'\x80ORIGIN/a')
vers=0x501c; va=0x801c
s32(seed,rows[0x6ffffff0],va);s32(seed,rows[29],31);seed[vers:vers+4]=b'\0\0\2\0'
sym=mapped(seed,U(seed,rows[6]))+16
print('symbol',hex(sym),'st_info/other/shndx',seed[sym+12:sym+16].hex())
archive=Path.home()/'.cache/patchelf-research/verified-native/ad0781fb1315bb899cef974e1f61c2e2c4db4eadb9b50993011198389d555a25/patchelf.zst'
fd=os.memfd_create('selected-patchelf'); proc='/proc/self/fd/'+str(fd)
subprocess.run(['zstd','-dc',archive],stdout=fd,check=True)
assert hashlib.file_digest(open(proc,'rb'),'sha256').hexdigest()==archive.parent.name
for name in ['import','already','hidden','lowbits','slot-one','same-request','distinct-request']:
 b=bytearray(seed)
 if name=='already': b[vers+3]=128
 if name=='hidden': b[sym+13]=2
 if name=='lowbits': p.joinpath('lowtext').write_bytes(b'\x81ORIGIN/a')
 if name in ['same-request','distinct-request']:
  p.joinpath('slottext').write_bytes(b'\x01ORIGIN/a')
  req=mapped(b,U(b,rows[0x6ffffffe]))
  first=req+U(b,req+8); second=first+U(b,first+12)
  if name=='same-request': b[second:second+12]=b[first:first+12]
  struct.pack_into('<H',b,second+6,0x0102)
 if name=='slot-one': b[vers+2]=1
 src=p/name;src.write_bytes(b);dest=p/(name+'.out');dest.write_bytes(b'sentinel')
 cmd=[proc,'--set-rpath','@'+str(p/('lowtext' if name=='lowbits' else 'slottext' if name.endswith('-request') else 'text')),'--replace-needed','libchoice.so','VER_2','--output',str(dest),str(src)]
 rr=subprocess.run(cmd,pass_fds=(fd,),capture_output=True);out=dest.read_bytes()
 print(json.dumps(dict(name=name,status=rr.returncode,src=hashlib.sha256(b).hexdigest(),out=hashlib.sha256(out).hexdigest(),old=b[vers:vers+4].hex(),fresh=out[vers:vers+4].hex(),sentinel=out==b'sentinel',stderr=rr.stderr.decode(errors='replace'))))
