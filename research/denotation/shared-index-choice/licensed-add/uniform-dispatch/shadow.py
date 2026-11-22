"""Construct the original package observers from the established GNU two-row source."""
import struct


def shadow(source, sections, backing, terminal=True, header=None):
    data = bytearray(source)
    table, = struct.unpack_from("<Q",data,40)
    sections = sections(data)
    dyn = sections[".dynamic"][2]
    rows=[]
    for at in range(dyn[4],dyn[4]+dyn[5],16):
        tag, = struct.unpack_from("<Q",data,at)
        if tag==0:
            break
        rows.append((tag,at))
    start, = [at for tag,at in rows if tag==29]
    stop = rows[-1][1] if terminal else start
    row = data[start:start+16]
    data[start:stop] = data[start+16:stop+16]
    data[stop:stop+16] = row
    field = stop+8
    address = dyn[3]+field-dyn[4]
    index, _, old = sections[".comment"]
    sh = table+64*index
    struct.pack_into("<I",data,sh+4,8 if backing=="nobits" else 1)
    struct.pack_into("<QQQQ",data,sh+8,3,address,field if backing=="physical" else old[4],1)
    struct.pack_into("<Q",data,sh+56,0)
    bss = sections[".bss"][0]
    if header:
        base = table+64*bss
        struct.pack_into("<I",data,base+4,1 if header=="file" else 8)
        struct.pack_into("<QQ",data,base+8,2,128)
        if header=="file":
            struct.pack_into("<Q",data,base+24,128)
        struct.pack_into("<Q",data,base+32,1)
    for tab in [".dynsym",".symtab"]:
        section = sections[tab][2]
        names = next(h[4] for i,_,h in sections.values() if i==section[6])
        for at in range(section[4],section[4]+section[5],section[9]):
            off = names+struct.unpack_from("<I",data,at)[0]
            name = data[off:data.index(0,off)]
            if name==b"watch":
                struct.pack_into("<HQ",data,at+6,index,address)
            if header and tab==".symtab" and name==b"$d" and struct.unpack_from("<H",data,at+6)[0]==bss:
                data[at+4]=1
                struct.pack_into("<QQ",data,at+8,128,1)
    return bytes(data),field
