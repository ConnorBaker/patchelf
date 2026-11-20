import argparse,struct
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("source",type=Path);p.add_argument("output",type=Path)
a=p.parse_args();b=bytearray(a.source.read_bytes())
assert b[:6]==b"\x7fELF\x02\x01"
un=lambda fmt,off:struct.unpack_from("<"+fmt,b,off)
pk=lambda fmt,off,*values:struct.pack_into("<"+fmt,b,off,*values)
ph,sh=un("QQ",32);ps,pn,ss,sn=un("HHHH",54)
secs=[(sh+i*ss,*un("IIQQQQIIQQ",sh+i*ss)) for i in range(sn)]
sym,=[r for r in secs if r[2]==11]
dyn,=[r for r in secs if r[2]==6]
dpos=dyn[5];dva=dyn[4]
rows=[(pos,*un("QQ",pos)) for pos in range(dpos,dpos+dyn[6],16)]
null=next(pos for pos,t,v in rows if not t); symrow,=[pos for pos,t,v in rows if t==6]
pk('QQQ',sym[0]+16,dva+null-dpos,null,24)
pk('Q',symrow+8,dva+null-dpos)
a.output.write_bytes(b)
print("DYNAMIC null shares st_name at",null)
