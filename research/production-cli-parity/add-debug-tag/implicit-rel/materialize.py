import pathlib as P,struct as T
b=bytearray(P.Path('libprobe.so').read_bytes());off=T.unpack_from('<I',b,32)[0];sz,n=T.unpack_from('<HH',b,46);ss=list(T.iter_unpack('<10I',b[off:off+n*sz]));d=next(x for x in ss if x[1]==6);r=next(x for x in ss if x[1]==9);idx=next(i for i,t in enumerate(T.iter_unpack('<II',b[d[4]:d[4]+d[5]])) if t[0]==0)
for k,read,rel,hidden in [('tag',0,0,False),('next',8,8,False),('not-relocated',0,None,False),('tag-hidden',0,0,True)]:
 c=bytearray(b)
 if rel is not None:T.pack_into('<I',c,r[4],d[3]+idx*8+rel)
 if hidden:T.pack_into('<I',c,off+ss.index(r)*sz+4,1)
 for old,new in [(0x12345678,idx*8+read),(0x23456789,d[3])]:
  T.pack_into('<I',c,c.index(T.pack('<I',old)),new)
 p=P.Path(k);p.mkdir(exist_ok=True);(p/'libprobe.so').write_bytes(c)
