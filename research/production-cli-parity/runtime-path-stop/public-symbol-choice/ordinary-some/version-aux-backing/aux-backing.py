"""Hold the virtual GNU requirement fixed and vary its auxiliary's file backing."""
from pathlib import Path
import sys,struct,subprocess,json,os,ctypes
source,original,editor,providers,out=map(Path,sys.argv[1:6]);out.mkdir()
unowned=sys.argv[6:]==['--unowned-header']
assert len(sys.argv)==6 or unowned
(out/'old').symlink_to((providers/'old').resolve(),target_is_directory=True)
(out/'new').symlink_to((providers/'new').resolve(),target_is_directory=True)
rows=[]
read=lambda p:subprocess.run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).answer())',p],capture_output=True,text=True)
for name,where in [('linear',0x30000),('split',0x40000)]:
 b=bytearray(source.read_bytes());orig=original.read_bytes()
 ph=struct.unpack_from('<Q',b,32)[0];pw=struct.unpack_from('<H',b,54)[0];sh=struct.unpack_from('<Q',b,40)[0];sw,sn=struct.unpack_from('<HH',b,58)
 assert struct.unpack_from('<Q',b,ph+3*pw+16)[0]==0x60000
 for i in range(sn):
  pos=sh+i*sw
  if struct.unpack_from('<I',b,pos+4)[0]==0x6ffffffe:
   b[pos+16:pos+40]=orig[pos+16:pos+40]
 # A harmless section covers the final segment so ordinary file-body handling includes it.
 names_index=struct.unpack_from('<H',b,62)[0]
 names_pos=struct.unpack_from('<Q',b,sh+names_index*sw+24)[0]
 for i in range(sn):
  pos=sh+i*sw;name_index=struct.unpack_from('<I',b,pos)[0]
  if b[names_pos+name_index:].split(b'\0',1)[0]==b'.comment':
   struct.pack_into('<QQ',b,pos+24,where,16)
  if not unowned and b[names_pos+name_index:].split(b'\0',1)[0]==b'.eh_frame_hdr':
   struct.pack_into('<QQQ',b,pos+16,0x60000,0x20000,16)
 aux=bytes(b[0x20010:0x20020]);assert len(aux)==16
 b+=bytes(where+16-len(b))
 struct.pack_into('<I',b,0x20008,0x10000)
 struct.pack_into('<QQ',b,ph+3*pw+32,16,16)
 struct.pack_into('<II6Q',b,ph+4*pw,1,4,where,0x70000,0x70000,16,16,0x10000)
 b[where:where+16]=aux
 src=out/(name+'.so');src.write_bytes(b);dst=out/(name+'-target.so');dst.write_bytes(b'SENTINEL')
 cmd=subprocess.run([editor,'--set-rpath','$ORIGIN/new','--output',dst,src],capture_output=True,text=True)
 a=read(src);t=read(dst) if cmd.returncode==0 else None
 rows.append(dict(name=name,src=[a.returncode,a.stdout,a.stderr],command=[cmd.returncode,cmd.stderr],target=[t.returncode,t.stdout,t.stderr] if t else None))
 if unowned:
  marker=b'$ORIGIN/old\0'
  assert b.count(marker)==1
  manual=out/(name+'-manual.so')
  manual.write_bytes(b.replace(marker,b'$ORIGIN/new\0'))
  m=read(manual)
  rows[-1]['manual']=[m.returncode,m.stdout,m.stderr]
print(json.dumps(rows,indent=2))
