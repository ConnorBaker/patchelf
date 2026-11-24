import struct

def storage(b):
    w = 4*b[4]
    order = '<' if b[5]==1 else '>'
    def at(fmt, off):
        return struct.unpack_from(order+fmt,b,off)
    po,so = at('2I' if w==4 else '2Q',28 if w==4 else 32)
    eh, ps, pn, ss, sn, ns=at('6H',40 if w==4 else 52)
    sections=[at('10I' if w==4 else 'II4QII2Q',so+i*ss) for i in range(sn)]
    shstr=sections[ns][4]
    def name(off):
        return b[off:b.index(0,off)].decode()
    rows={name(shstr+s[0]):s for s in sections}
    assert len(rows)==len(sections) and sections[0][5]==0
    ph=[at('8I' if w==4 else 'II6Q',po+i*ps) for i in range(pn)]
    progs=[(p[0],p[1],p[4]) if w==4 else (p[0],p[2],p[5]) for p in ph]
    assert all(kind!=0 or size==0 for kind,_,size in progs)
    loads=sorted((off,(p[2] if w==4 else p[3]),n) for p,(kind,off,n) in zip(ph,progs) if kind==1)
    assert len(loads)==2
    (a,va,n),(b0,vb,_) = loads
    gaps_between_loads=(b0-(a+n),vb-(va+n))
    assert gaps_between_loads[0]!=0 or gaps_between_loads[1]!=0
    def capacity(section, exclude):
        _,_,_,_,o,size,*_=rows[section]
        end = min(p+l for kind,p,l in progs if kind==1 and p<=o and o+size<=p+l)
        spans=[(0,eh),(po,pn*ps),(so,sn*ss)] + [(s[4],s[5]) for n,s in rows.items() if n!=section and s[1]!=8] + [(p,l) for kind,p,l in progs if kind not in (1,exclude)]
        for p,l in spans:
            if l and p+l>o+size: end=min(end,max(o+size,p))
        gap=b[o+size:end]
        room=next((i for i,x in enumerate(gap) if x),len(gap))
        return (o,size,room)
    _,i,ig=capacity('.interp',3)
    off,p,pg=capacity('.dynstr',-1)
    dyn=rows['.dynamic']
    tags=[at('2I' if w==4 else '2Q',j)[0] for j in range(dyn[4],dyn[4]+dyn[5],2*w)]
    def private_gaps():
        # A generous upper bound. Reclaim both old sites, any padding, and
        # allow use of writable or executable LOADs without checking live VAs.
        used=[(0,eh),(po,pn*ps),(so,sn*ss)]
        used += [(s[4],s[5]) for n,s in rows.items() if n not in ('.interp','.dynstr') and s[1]!=8]
        used += [(pos,n) for kind,pos,n in progs if kind not in (1,3)]
        free=[]
        for kind,start,n in progs:
            if kind!=1: continue
            end=start+n
            for pos,length in sorted(used):
                if length and start<end and pos+length>start and pos<end:
                    free.append(max(0,pos-start))
                    start=max(start,pos+length)
            free.append(max(0,end-start))
        return sorted(free,reverse=True)
    gaps=private_gaps()
    pool=b[off:off+p]
    symbols=rows['.dynsym']
    live={0}
    for j in range(symbols[4],symbols[4]+symbols[5],symbols[9]):
        live.add(at('I',j)[0])
    for j in range(dyn[4], dyn[4]+dyn[5],2*w):
        tag,idx=at('2I' if w==4 else '2Q',j)
        if tag==0: break
        if tag in (1,14,15,29): live.add(idx)
    extra=b'/foo:/bar:/xxxxxxxxxxxxxxx'
    protected={j for i in live for j in range(i,pool.index(0,i)+1)}
    fits=any(all(j+k not in protected or pool[j+k]==x for k,x in enumerate(extra+b'\0'))
             for j in range(p-len(extra)))
    names={pool[i:pool.index(0,i)] for i in live} | {extra}
    lower=1+sum(len(n)+1 for n in names if n and not any(other!=n and other.endswith(n) for other in names))
    both_fit=bool(gaps and (gaps[0]>=lower+27 or (len(gaps)>1 and gaps[0]>=lower and gaps[1]>=27)))
    return dict(load_file_va_gaps=gaps_between_loads, largest_reclaimable=gaps[:2], two_ranges_fit_optimistic=both_fit, minimal_named_pool=lower,original_indices_can_fit=fits,interp=i,interp_gap=ig,pool=p,pool_gap=pg,spare_rows=len(tags)-tags.index(0)-1,
                path_present=b'/foo:/bar:/xxxxxxxxxxxxxxx\0' in b[off:off+p])
