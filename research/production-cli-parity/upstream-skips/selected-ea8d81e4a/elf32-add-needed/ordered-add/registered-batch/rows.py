"""Reopen every table from its own image; distinguish hidden numeric rows and retained name order."""
import collections,hashlib,importlib.util,json,struct,sys
from pathlib import Path
fixtures,source,out=map(Path,sys.argv[1:])
sys.path.insert(0,str(fixtures))
spec=importlib.util.spec_from_file_location("case70",fixtures/"add-needed-anchor.py")
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
def read(image,va):
    rows=[]
    for i in range(len(image.data)//8):
        t,n=struct.unpack("<II",image.mapped(va+8*i,8))
        if not t:return rows
        rows.append((t,n))
    raise ValueError("unterminated")
def extent(im):return next((p[2],p[4])for p in im.programs if p[0]==2)
obs=[]
for stem in ["ordinary","large","client","stripped"]:
    src=module.Image((source/stem).read_bytes());oldva,oldsize=extent(src);old=read(src,oldva)
    for mode in ["sparse","compact"]:
        path=out/(stem+"-"+mode)
        if not path.exists():
            assert (stem,mode)==("client","compact")
            continue
        b=path.read_bytes();im=module.Image(b);va,size=extent(im);fresh=read(im,va);fixed=read(im,oldva)
        assert len(old)+2==len(fresh) and len(old)==len(fixed) and oldsize+16==size
        assert im.names(va)==im.names(oldva)==[b"libbar.so",b"libfoo.so"]+src.names(oldva)
        names=[r for r in fresh if r[0]==1]; extra=names[:2]; sz=[n for t,n in fresh if t==10];pool=[n for t,n in fresh if t==5];assert len(sz)==len(pool)==1
        projected=[(t,pool[0] if t==5 else sz[0] if t==10 else n) for t,n in old]
        assert collections.Counter(fresh)==collections.Counter(projected+extra)
        diff=list((collections.Counter(fresh)-collections.Counter(fixed)).elements())
        assert len(diff)==2 and all(t not in [0,1,5,10,14,15,21,29] for t,n in diff) and not (collections.Counter(fixed)-collections.Counter(fresh))
        if mode=="sparse":assert va+16==oldva and fresh[2:]==fixed
        for i,(t,n) in enumerate(old):
            if t==21:assert fresh[i+2]==(t,n) and fixed[i]==(t,n)
        obs.append(dict(stem=stem,mode=mode,oldVA=oldva,newVA=va,oldRows=len(old),newRows=len(fresh),boundedRows=len(fixed),omitted=diff,needed=names,hash=hashlib.sha256(b).hexdigest()))
print(json.dumps(obs,indent=2))
