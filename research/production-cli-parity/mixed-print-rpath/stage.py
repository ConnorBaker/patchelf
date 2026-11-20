#!/usr/bin/env python3
"""Construct a bounded query/order discriminator, not a native-validity fixture."""
from pathlib import Path
import argparse,struct
p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);a=p.parse_args();assert a.source.resolve()!=a.output.resolve()
b=bytearray(a.source.read_bytes());assert b[:6]==b'\x7fELF\x02\x01'
ph=struct.unpack_from('<Q',b,32)[0];sz,n=struct.unpack_from('<HH',b,54)
rows=[struct.unpack_from('<IIQQQQQQ',b,ph+i*sz) for i in range(n)];dy=next(r for r in rows if r[0]==2);load=next(r for r in rows if r[0]==1 and r[2]<=7<r[2]+r[5]);addr=load[3]+7-load[2]
for x in range(dy[2],dy[2]+dy[5],16):
 t,v=struct.unpack_from('<QQ',b,x)
 if t==0:break
 if t in (5,10,15,29):struct.pack_into('<Q',b,x+8,{5:addr,10:2,15:0,29:0}[t])
a.output.write_bytes(b)
