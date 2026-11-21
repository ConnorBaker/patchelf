import struct

def fixtures(b):
    fmt = '<' if b[5] == 1 else '>'
    phoff=struct.unpack_from(fmt+'I',b,28)[0];shoff=struct.unpack_from(fmt+'I',b,32)[0];pn=struct.unpack_from(fmt+'H',b,44)[0];sn=struct.unpack_from(fmt+'H',b,48)[0]
    ph=lambda i:struct.unpack_from(fmt+'IIIIIIII',b,phoff+32*i)
    sh=lambda i:struct.unpack_from(fmt+'IIIIIIIIII',b,shoff+40*i)
    cache=next(i for i in range(sn)if sh(i)[1]==7 and sh(i)[4]==0x30000);seg=next(i for i in range(pn)if ph(i)[0]==4 and ph(i)[1]==0x30000);rec=sh(cache)[4];va=sh(cache)[3]
    comment=next(i for i in range(sn)if sh(i)[1]==1 and not sh(i)[2]&2 and sh(i)[5]>0)
    variants={'dedicated':b}
    def words(base,changes):
     x=bytearray(base)
     for at,v in changes:struct.pack_into(fmt+'I',x,at,v)
     return bytes(x)
    variants['erased-link']=words(b,[(shoff+comment*40+24,cache)])
    variants['erased-info']=words(b,[(shoff+comment*40+8,sh(comment)[2]|0x40),(shoff+comment*40+28,cache)])
    empty=next(i for i in range(1,sn) if sh(i)[5]==0 and sh(i)[1]==1)
    dynsym=next(i for i in range(sn) if sh(i)[1]==11)
    for kind in [4,9]:
     variants['erased-empty-'+str(kind)]=words(b,[(shoff+empty*40+4,kind),(shoff+empty*40+24,dynsym),(shoff+empty*40+28,cache),(shoff+empty*40+36,12 if kind==4 else 8)])
    variants['ignored-info']=words(b,[(shoff+comment*40+8,sh(comment)[2]&~0x40),(shoff+comment*40+28,cache)])
    
    syms=next(i for i in range(sn)if sh(i)[1]==2)
    x=bytearray(b);struct.pack_into(fmt+'H',x,sh(syms)[4]+16+14,cache);x[sh(syms)[4]+16+12]=3
    variants['erased-section-symbol']=bytes(x)
    variants['named-only']=words(b,[(phoff+seg*32,0)])
    variants['load-shell']=words(b,[(phoff+(seg-1)*32+20,ph(seg-1)[5]+1)])
    
    for k in [0,1]:
     x=bytearray(b);struct.pack_into(fmt+'IIIIIIII',x,phoff+2*32,0x6ffea000,rec+k,va+k,va+k,1,1,4,1);variants['alias-'+str(k)]=bytes(x)
    x=bytearray(b)+bytearray(16);struct.pack_into(fmt+'I',x,phoff+seg*32+16,ph(seg)[4]+16);struct.pack_into(fmt+'I',x,phoff+seg*32+20,ph(seg)[5]+16);lastload=seg-1;struct.pack_into(fmt+'I',x,phoff+lastload*32+16,ph(lastload)[4]+16);struct.pack_into(fmt+'I',x,phoff+lastload*32+20,ph(lastload)[5]+16);variants['packed-area']=bytes(x)
    return variants
