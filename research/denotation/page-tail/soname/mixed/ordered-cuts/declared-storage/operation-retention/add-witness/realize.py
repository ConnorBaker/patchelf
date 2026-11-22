"""Concrete layout for the RX sample. Reuse actual ADD rows/pool and separated native LOADs."""
import struct
from pathlib import Path

def fields(b):
    ph=struct.unpack_from("<Q",b,32)[0];sh=struct.unpack_from("<Q",b,40)[0]
    return ([(ph+i*56,struct.unpack_from("<II6Q",b,ph+i*56)) for i in range(struct.unpack_from("<H",b,56)[0])],
            [(sh+i*64,struct.unpack_from("<IIQQQQIIQQ",b,sh+i*64)) for i in range(struct.unpack_from("<H",b,60)[0])])
def q(b,off,val):struct.pack_into("<Q",b,off,val)
def realize(original,added,placed):
    b=bytearray(placed);op,os=fields(original);ap,asec=fields(added);p,s=fields(b)
    i=next(i for i,(_,r) in enumerate(s) if r[1]==6)
    si=s[i][1][6];sh,dyn=s[i];ph,dh=next(x for x in p if x[1][0]==2)
    pool=added[asec[si][1][4]:sum(asec[si][1][4:6])]
    po,pr=s[si];lp,load=next((a,r) for a,r in p if r[0]==1 and r[2]<=pr[4]<r[2]+r[5])
    assert pr[4]+len(pool)==struct.unpack_from("<Q",b,40)[0]
    b[pr[4]:pr[4]+len(pool)]=pool;q(b,po+32,len(pool))
    q(b,lp+32,pr[4]-load[2]+len(pool));q(b,lp+40,pr[4]-load[2]+len(pool))
    adr=asec[i][1]; rows=bytearray(added[adr[4]:adr[4]+adr[5]])
    for off in range(0,len(rows),16):
        if struct.unpack_from("<Q",rows,off)[0]==5:q(rows,off+8,pr[3])
    at=dyn[4]-16;va=dyn[3]-16;active=len(rows);extent=active+16
    assert active==176 and original[dyn[4]+160]==0x85
    got,gr=s[i-1];assert gr[4]+gr[5]==dyn[4] and not any(b[gr[4]:gr[4]+gr[5]])
    newgot=at+extent
    assert newgot+gr[5]<=os[i][1][4]+os[i][1][5] and not any(original[newgot:newgot+gr[5]])
    q(b,got+16,va+extent);q(b,got+24,newgot);b[newgot:newgot+gr[5]]=bytes(gr[5])
    got0=s[i-2][1];assert struct.unpack_from("<Q",b,got0[4])[0]==dyn[3];q(b,got0[4],va)
    for off,val in [(sh+16,va),(sh+24,at),(sh+32,extent),(ph+8,at),(ph+16,va),(ph+24,va),(ph+32,active),(ph+40,active)]:q(b,off,val)
    b[at:at+active]=rows
    b[at+active:at+extent]=original[at+active:at+extent]
    return bytes(b)
if __name__=="__main__":
    import sys
    orig,add,placed,out=map(Path,sys.argv[1:]);out.write_bytes(realize(orig.read_bytes(),add.read_bytes(),placed.read_bytes()));out.chmod(0o755)
