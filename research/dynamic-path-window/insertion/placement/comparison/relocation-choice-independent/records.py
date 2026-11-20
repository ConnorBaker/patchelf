"""Bounded independent ELF64 little-endian interpreter for the review controls."""
import struct
def dynamic(b):
    assert b[:6]==b'\x7fELF\x02\x01'
    ph=struct.unpack_from('<Q',b,32)[0]
    stride,n=struct.unpack_from('<HH',b,54)
    ps=[struct.unpack_from('<IIQQQQQQ',b,ph+i*stride) for i in range(n)]
    d,=[r for r in ps if r[0]==2]
    tags={}
    for t,v in struct.iter_unpack('<QQ',b[d[2]:d[2]+d[5]]):
        if not t: break
        tags.setdefault(t,[]).append(v)
    def offset(va,w):
        p,=[r for r in ps if r[0]==1 and r[3]<=va and va+w<=r[3]+r[5]]
        return p[2]+va-p[3]
    return tags,offset
def records(b):
    tags,off=dynamic(b)
    def one(t): [v]=tags[t];return v
    pool=off(one(5),one(10));size=one(10);sym=one(6);assert one(11)==24
    def name(i):
        idx=struct.unpack_from('<I',b,off(sym+i*24,24))[0]
        return [i, None if idx==0 else b[pool+idx:b.index(0,pool+idx,pool+size)].hex()]
    def role(tag,width):
        if tag not in tags:return []
        count=one(width);start=off(one(tag),count)
        rows=[]
        for i in range(count//24):
            p=start+i*24
            site,info,addend=struct.unpack_from('<QQq',b,p)
            rows.append({'offset':p,'site':site,'code':info&0xffffffff,'ordinal':info>>32,'addend':addend,'name':name(info>>32)})
        return rows
    return [role(7,8),role(23,2)]
def with_ordinal(b,row,i):
    x=bytearray(b);struct.pack_into('<I',x,row['offset']+12,i)
    return bytes(x)
