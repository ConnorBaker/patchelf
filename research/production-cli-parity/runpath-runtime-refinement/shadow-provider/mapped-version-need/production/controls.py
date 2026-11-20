import argparse,hashlib,json,os,shutil,struct,subprocess,tempfile
from pathlib import Path
args=argparse.ArgumentParser()
for k in ("fixture","editor","qemu","sysroot"):args.add_argument(k,type=Path)
a=args.parse_args()
u32=lambda b,i:struct.unpack_from("<I",b,i)[0]
u16=lambda b,i:struct.unpack_from("<H",b,i)[0]
sha=lambda b:hashlib.sha256(b).hexdigest()
result={}
with tempfile.TemporaryDirectory() as tmp:
 d=Path(tmp);(d/"a").mkdir()
 for source,name in (("old.so","libchoice.so"),("both.so","VER_2")):shutil.copy2(a.fixture/source,d/"a"/name)
 for key,ptr,idx in (("adjacent",0x85a0,2),("equal-high-half",0x85a6,16),("writable-page",0x85a2,8),("no-dynsym-section",0x85a2,8),("without-alternate",0x85a2,8),("sparse-static-tail",0x85a2,8),("sparse-static-prefix",0x85a2,8),("equivalent-sparse",0x85a2,8)):
  b=bytearray((a.fixture/"one").read_bytes())
  struct.pack_into("<I",b,0x6fd8,ptr);struct.pack_into("<H",b,0x55b6,idx);struct.pack_into("<H",b,0x55c6,58)
  if key not in ("without-alternate","sparse-static-tail","sparse-static-prefix","equivalent-sparse"):b[0x55e0:0x55e4]=b[0x55a2:0x55a6]
  if key in ("sparse-static-tail","sparse-static-prefix"):
   struct.pack_into("<I",b,0x4004+7*16,14 if key=="sparse-static-tail" else 8)
  if key=="equivalent-sparse":
   b[0x55c0:0x55c4]=b[0x55b0:0x55b4]
   b[0x55c8:0x55cc]=b[0x55b8:0x55bc]
  if key=="writable-page":struct.pack_into("<I",b,u32(b,28)+4*32+24,6)
  if key=="no-dynsym-section":
   sh=u32(b,32);st,n=struct.unpack_from("<HH",b,46)
   hits=[sh+i*st for i in range(n) if u32(b,sh+i*st+4)==11];assert len(hits)==1
   struct.pack_into("<I",b,hits[0]+4,1)
  src=d/key;src.write_bytes(b);src.chmod(0o755);dst=d/(key+".out");dst.write_bytes(b"untouched");dst.chmod(0o755)
  def guest(p):return subprocess.run([a.qemu,"-L",a.sysroot,p],cwd=d,env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},capture_output=True,timeout=20).returncode
  before=guest(src)
  run=subprocess.run([a.editor,"--replace-needed","libchoice.so","VER_2","--output",dst,src],capture_output=True,timeout=20)
  o=dst.read_bytes()
  entry={"source":sha(b),"before":before,"status":run.returncode,"diagnostic":run.stderr.decode().strip()}
  if run.returncode:
   assert o==b"untouched"
  else:
   addr=u32(o,0x6fd8);entry.update(output=sha(o),after=guest(dst),source_pointer=ptr,target_pointer=addr,declared_symbol1_version=u16(o,0x5000+(addr-0x8000)+2))
   if key in ("without-alternate","sparse-static-tail","sparse-static-prefix","equivalent-sparse"):
    expected=bytearray(b)
    for start in (0x1008,0x5008): expected[start:start+6]=b"VER_2\0"
    entry["exact_source_spelling"]=o==expected
    entry["edits"]=[i for i,(x,y) in enumerate(zip(b,o)) if x!=y]
  assert src.read_bytes()==b and before==35,(key,entry)
  result[key]=entry
 print(json.dumps({"editor":sha(a.editor.read_bytes()),"cases":result},indent=2))
