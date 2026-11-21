"""Compare original and requested modes independently on actual package files."""
import hashlib
from pathlib import Path
import subprocess
import struct

def run(grid,stage,env,fixtures):
    H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    records={}
    for name in ["free.elf","occupied.elf","provider.elf.prepared","provider.elf.occupied"]:
        src=fixtures/name
        stem=stage/(name+".grid")
        subprocess.run(["lean","--run",grid,src,stem],cwd=stage,env=env,check=True)
        get=lambda end:Path(str(stem)+"."+end)
        original=get("source-runpath")
        loc=[i for i,(a,b) in enumerate(zip(src.read_bytes(),original.read_bytes(),strict=True)) if a!=b]
        assert loc==[556 if name in ("free.elf","occupied.elf") else 708]
        assert (src.read_bytes()[loc[0]],original.read_bytes()[loc[0]])==(15,29)
        obs={}
        for which in ["same-visible","different"]:
            per_source={}
            for group in ["r","u"]:
                forced=get(group+"."+which+".forced")
                ordinary=get(group+"."+which+".ordinary")
                left,right=forced.read_bytes(),ordinary.read_bytes()
                delta=[i for i,(a,b) in enumerate(zip(left,right,strict=True)) if a!=b]
                assert delta==loc and (left[loc[0]],right[loc[0]])==(15,29)
                per_source[group]=[H(forced),H(ordinary),forced.stat().st_size]
            obs[which]=per_source
        watches={}
        if name in ("free.elf","occupied.elf"):
            for initial,plain in [(15,src),(29,original)]:
                for label,offset in [("tag",556),("index",560)]:
                    alias=stage/(name+"."+str(initial)+"."+label)
                    data=bytearray(plain.read_bytes())
                    symbol=0x107cc+53*16
                    assert struct.unpack_from("<IIBBH",data,symbol+4)==(0x40021c,0,1,0,6)
                    struct.pack_into("<II",data,symbol+4,0x400000+offset,1)
                    alias.write_bytes(data)
                    trace=subprocess.check_output(["lean","--run",grid,"watch",alias,str(initial),label],
                        cwd=stage,env=env,text=True)
                    watches[str(initial)+"-"+label]=[H(alias),trace.splitlines()]
        records[name]=dict(rpath=H(src),runpath=H(original),originalTagByte=loc[0],requests=obs,objectWatches=watches)
    return records
