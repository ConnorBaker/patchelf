"""Produce distinguishable DYNSYM names on a disposable copy of a pinned apt."""
import struct

def sections(data):
    off=struct.unpack_from("<Q",data,40)[0]
    stride,count=struct.unpack_from("<HH",data,58)
    return [(off+i*stride,struct.unpack_from("<IIQQQQIIQQ",data,off+i*stride)) for i in range(count)]

def names(data,offset,size,poff,psize):
    pool=data[poff:poff+psize]
    ans=[]
    for i in range(size//24):
        index=struct.unpack_from("<I",data,offset+i*24)[0]
        ans.append(None if index==0 else bytes(pool[index:pool.index(0,index)]).hex())
    return ans

def linked_names(data):
    rows=sections(data)
    tables=[t for _,t in rows if t[1]==11]
    result=[]
    for t in tables:
        p=rows[t[6]][1]
        assert p[1]==3 and t[9]==24 and t[5]%24==0
        result.append(names(data,t[4],t[5],p[4],p[5]))
    return result

def fixtures(src):
    row=sections(src)[5][1]; off,n=row[4],row[5]
    assert off==696 and n==55*24
    def alias(index,nameslot=3):
        result=bytearray(src)
        struct.pack_into('<I',result,off+nameslot*24,index)
        return bytes(result)
    result={'pristine':src,'no-name':alias(0),'nonzero-empty':alias(1693),
            'reserved-nonzero':alias(56,0),'fresh-alias':alias(1691),'duplicate':alias(struct.unpack_from('<I',src,off+4*24)[0])}
    b=bytearray(src)
    a,bpos=off+3*24,off+4*24
    b[a:a+4],b[bpos:bpos+4]=b[bpos:bpos+4],b[a:a+4]
    result['swap']=bytes(b)
    b=bytearray(src); b[off+3*24+4] ^= 1
    result['non-name-column']=bytes(b)
    # A physically distinct table for the section reader while runtime DT_SYMTAB
    # still points into the original load segment. Each source has only one DYNSYM section.
    b=bytearray(result['fresh-alias']); newoff=len(b); b.extend(src[off:off+n])
    struct.pack_into('<Q',b,sections(src)[5][0]+24,newoff)
    result['split-owner']=bytes(b)
    # Same DYNSYM row and sh_offset; its sh_link selects a different pool.
    pool=sections(src)[6][1];b=bytearray(result['fresh-alias']); newoff=len(b); b.extend(src[pool[4]:pool[4]+pool[5]])
    spare=sections(src)[26][0]
    struct.pack_into('<IIQQQQIIQQ',b,spare,0,3,0,0,newoff,pool[5],0,0,1,0)
    struct.pack_into('<I',b,sections(src)[5][0]+40,26)
    result['split-link']=bytes(b)
    # Independent second DYNSYM references genuine exported symbol rows without replacing first.
    b=bytearray(src)
    struct.pack_into('<IIQQQQIIQQ',b,spare,0,11,0,0,off,n,6,3,8,24)
    result['other-address-table']=bytes(b)
    struct.pack_into('<Q',b,spare+16,row[3])
    result['same-address-table']=bytes(b)
    # Preserve all DT_SYMTAB, stride, map and pool agreements but shrink the
    # section-supplied cardinality below ordinal 3, addressed by DT_JMPREL.
    b=bytearray(result['fresh-alias'])
    struct.pack_into('<Q',b,sections(src)[5][0]+32,3*24)
    result['short-count']=bytes(b)
    return result

def runtime_name(data,ordinal):
    pht=struct.unpack_from('<Q',data,32)[0]
    stride,count=struct.unpack_from('<HH',data,54)
    progs=[struct.unpack_from('<IIQQQQQQ',data,pht+i*stride) for i in range(count)]
    dy,=[p for p in progs if p[0]==2]
    vals={}
    for tag,v in struct.iter_unpack('<QQ',data[dy[2]:dy[2]+dy[5]]):
        if not tag: break
        vals[tag]=v
    def file_off(va,width):
        p,=[p for p in progs if p[0]==1 and p[3]<=va and va+width<=p[3]+p[5]]
        return p[2]+va-p[3]
    assert vals[11]==24
    index=struct.unpack_from('<I',data,file_off(vals[6]+ordinal*24,4))[0]
    pool=file_off(vals[5],vals[10])
    return None if index==0 else bytes(data[pool+index:data.index(0,pool+index,pool+vals[10])]).hex()

def elected(data):
    """Finite AArch64 little-endian oracle reading both runtime roles and numeric section linkage."""
    pht=struct.unpack_from('<Q',data,32)[0]
    stride,count=struct.unpack_from('<HH',data,54)
    progs=[struct.unpack_from('<IIQQQQQQ',data,pht+i*stride) for i in range(count)]
    dy,=[p for p in progs if p[0]==2]
    tags={}
    for tag,val in struct.iter_unpack('<QQ',data[dy[2]:dy[2]+dy[5]]):
        if tag==0:break
        tags.setdefault(tag,[]).append(val)
    (address,), (stride,), (straddr,), (strsize,) = (tags[t] for t in (6,11,5,10))
    rows=sections(data)
    tab,=[t for _,t in rows if t[1]==11 and t[3]==address]
    pool=rows[tab[6]][1]
    if (stride,tab[9],tab[5]%24,pool[1],pool[3],pool[5])!=(24,24,0,3,straddr,strsize):
        raise ValueError('runtime and section roles differ')
    for row in (tab,pool):
        pr,=[p for p in progs if p[0]==1 and p[3]<=row[3] and row[3]+row[5]<=p[3]+p[5]]
        if pr[2]+row[3]-pr[3]!=row[4] or row[4]+row[5]>len(data):
            raise ValueError('runtime and section offsets differ')
    return names(data,tab[4],tab[5],pool[4],pool[5])
