from pathlib import Path
import sys,struct
base,out=map(Path,sys.argv[1:]);out.mkdir()
for name in ('complete-terminator','partial-padding','split-padding','both-short','both-spare','unequal-spare','original'):(out/name).write_bytes((base/name).read_bytes())
b=bytearray((out/'partial-padding').read_bytes())
u=struct.unpack_from
ph,sh=u('<QQ',b,32);ps,pn,ss,sn,si=u('<5H',b,54)
dp,=[ph+ps*i for i in range(pn) if u('<I',b,ph+ps*i)[0]==2];at=dp+32;assert at==320
dy=u('<Q',b,dp+8)[0];r=dy;t={}
while (k:=u('<Q',b,r)[0])!=0:t[k]=r+8;r+=16
patch=bytearray(b);struct.pack_into('<Q',patch,t[23],at);struct.pack_into('<Q',patch,t[2],24);(out/'records').write_bytes(patch)
st=u('<Q',b,sh+si*ss+24)[0]
for i in range(sn):
    s=sh+i*ss;name=st+u('<I',b,s)[0]
    if b[name:b.index(0,name)]==b'.gnu_debuglink':break
else:raise ValueError('missing elective nonallocated section')
# Leave sh_name, sh_type and link/flags intact and point an 8-byte, nonallocated and aligned debuglink at the two-byte filename, its zero terminator/pad and zero CRC.
struct.pack_into('<QQ',b,s+24,at,8);(out/'opaque').write_bytes(b)

# A benign process observer reads the high byte of PT_DYNAMIC.p_filesz from its
# mapped ELF header and exits with that byte. No changes to segment declarations.
data=bytearray((out/'partial-padding').read_bytes())
entry=u('<Q',data,24)[0];address=at+1;delta=address-entry
assert 0<=entry<17148 and -(1<<20)<=delta<1<<20
adr=0x10000001|((delta&3)<<29)|(((delta>>2)&0x7ffff)<<5)
struct.pack_into('<4I',data,entry,adr,0x39400020,0xd2800ba8,0xd4000001)
(out/'callback').write_bytes(data)
