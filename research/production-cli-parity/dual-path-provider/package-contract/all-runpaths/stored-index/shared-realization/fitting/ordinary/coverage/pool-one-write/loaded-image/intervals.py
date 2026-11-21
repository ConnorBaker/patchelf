"""Compare the product byte sweep against source-selected edit, object, and LOAD supports."""
from pathlib import Path
from collections import Counter
from array import array
import gzip, hashlib, json, struct

def table(b):
    p,s=struct.unpack_from('<QQ',b,32)
    k,n,j,m=struct.unpack_from('<HHHH',b,54)
    ph=[struct.unpack_from('<IIQQQQQQ',b,p+i*k) for i in range(n)]
    sh=[struct.unpack_from('<IIQQQQIIQQ',b,s+i*j) for i in range(m)]
    return ph,sh

def project(b,p,maxva,words):
    # The winning LOAD is overwritten in PHT order. Capture PF_R/W/X separately from byte outcome.
    ph,_=table(b)
    flags=bytearray([8])*maxva; nominal=bytearray(maxva)
    permit=bytearray(maxva); nominal_words=bytearray(maxva); origins=array('i',[-1])*maxva
    for kind,perm,off,va,_,filesz,memsz,_ in ph:
        if kind!=1:continue
        block=va//p*p; filebase=off//p*p
        end=lambda a:(a+p-1)//p*p
        if filesz:
            last=end(va+filesz)
            flags[block:last]=bytes([perm&7])*(last-block)
            origins[block:last]=array('i',range(filebase,filebase+last-block))
            permit[block:last]=bytes(last-block)
            for a,z in words:
                left=max(filebase,a);right=min(filebase+last-block,z)
                if left<right:permit[block+left-filebase:block+right-filebase]=bytes([1])*(right-left)
        if memsz>filesz:
            lo=va+filesz if filesz else block; hi=end(va+memsz)
            flags[lo:hi]=bytes([perm&7])*(hi-lo);origins[lo:hi]=array('i',[-1])*(hi-lo);permit[lo:hi]=bytes(hi-lo)
        nominal[va:va+memsz]=bytes([1])*memsz
        for a,z in words:
            left=max(off,a);right=min(off+filesz,z)
            if left<right:nominal_words[va+left-off:va+right-off]=bytes([1])*(right-left)
    return flags,origins,permit,nominal,nominal_words

def ranges(addresses):
    result = []
    for address in addresses:
        if result and result[-1][1] == address:
            result[-1][1] += 1
        else:
            result.append([address,address + 1])
    return result

def run(name,stage,page):
    b=Path(name).read_bytes();out=Path(name+'.'+stage).read_bytes();d=Path(f'{name}.{stage}.{page}.delta').read_bytes()
    yes=[i for i,s in enumerate(d) if s==1]
    g=[x.split() for x in Path(name+'.geometry').read_text().splitlines()]
    ws=[(int(a),int(a)+int(n)) for tag,a,n in (r for r in g if r[0]=='word')]
    _,pool,n,va=g[0];pool,n,va=map(int,[pool,n,va])
    # Old source path slots only, plus their copies inside the planned pool at (va,n).
    if stage=='clean':
        _,sh=table(b)
        for row in sh:
            if row[1]!=6:continue
            origpool=sh[row[6]][4]
            for i in range(row[4],row[4]+row[5],16):
                tag,index=struct.unpack_from('<QQ',b,i)
                if tag==0:break
                if tag in (15,29):
                    start=origpool+index;ws.append((start,b.index(0,start)+1))
    planned = [[int(value) for value in r[1:]] for r in g if r[0] == 'program']
    actual = [[row[i] for i in (0,1,2,3,5,6)] for row in table(out)[0]]
    assert planned == actual, (name, stage, 'program fields from original assignments')
    f,o,allow,nom,oldw=project(b,page,len(d),ws);h,r,allow2,_,_=project(out,page,len(d),ws)
    df=[i for i in range(len(d)) if f[i]!=8 and f[i]!=h[i]]
    outside=[i for i in yes if not(oldw[i] or va<=i<va+n)]
    unm=[i for i in yes if not(allow[i] or allow2[i])]
    objs={}
    for tag,t,j,base,size in (r for r in g if r[0] in ['decl','mapped']):
        base,size=map(int,[base,size]); inside=[i for i in yes if base<=i<base+size]
        if inside:objs[f'{tag}/{t}/{j}']=(len(inside),hex(inside[0]),hex(inside[-1]))
    grouped=Counter(o[i] for i in yes); of=0xf0069
    return {'changedValue':len(yes),'new':d.count(2),'lost':d.count(3),'changedOriginalLOADPermission':len(df),
        'changedOriginalReadableOutsideDeclaredMemsz':sum(not nom[i] for i in yes),
        'outsideNominalWordOrChosenPoolVA':len(outside),'outsideBothMappedWordPreimages':len(unm),
        'changedOriginalFileOffsetAliases':sum(n>1 for n in grouped.values()),'maxMultiplicity':max(grouped.values(),default=0),
        'offsetF0069ChangedVAs':[hex(i) for i in yes if o[i]==of],
        'enrolledObjects':objs,'valueIntervals':ranges(yes),'outsideExceptionIntervals':ranges(outside),
        'flagIntervals':ranges(df),'newIntervals':ranges([i for i,s in enumerate(d) if s==2]),
        'source':hashlib.sha256(b).hexdigest(),'output':hashlib.sha256(out).hexdigest()}

if __name__=='__main__':
    records={}
    for f in sorted(Path('.').glob('*.delta')):
        name,stage,page,_=f.name.split('.');res=run(name,stage,int(page));records[f'{name}/{stage}/{page}']=res
        print(name,stage,page,{k:v for k,v in res.items() if k not in ['valueIntervals','outsideExceptionIntervals','flagIntervals','newIntervals','source','output']})
    with gzip.GzipFile('intervals.json.gz','wb',mtime=0) as gz:gz.write(json.dumps(records,separators=(',',':')).encode())
