"""Extend the already authenticated ordinary SET graph with its source-only package reader."""
import ctypes
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import struct

HERE = Path(__file__).resolve().parent
NAMES = ["HeaderByte","NoteMemoryView","Read","Joined","FreeCell","AcquireWindow"]
RESEARCH = next(p for p in HERE.parents if p.name=="research")
HEADER = RESEARCH/"production-cli-parity/foreign-official-mips-pages/osabi-path/source-public/shared-header/HeaderByte.lean"

def dynamic_pointers(original, output, va, symbol):
    """Compare raw mapped bytes as well as the image-relative values of the actual dynamic pointers."""
    from overlap import sections
    class Map(ctypes.Structure):
        _fields_=[("bias",ctypes.c_ulong),("name",ctypes.c_char_p),("ld",ctypes.POINTER(ctypes.c_ulong))]
    lib=ctypes.CDLL(None)
    lib.dlmopen.argtypes=[ctypes.c_long,ctypes.c_char_p,ctypes.c_int]
    lib.dlmopen.restype=ctypes.c_void_p
    lib.dlsym.argtypes=[ctypes.c_void_p,ctypes.c_char_p]
    lib.dlsym.restype=ctypes.c_void_p
    def inspect(path,new_namespace=False):
        handle=(lib.dlmopen(-1,os.fsencode(path),os.RTLD_NOW) if new_namespace else ctypes.CDLL(str(path))._handle)
        assert handle
        lm=ctypes.POINTER(Map)()
        assert lib.dlinfo(ctypes.c_void_p(handle),2,ctypes.byref(lm))==0
        m=lm.contents
        raw=ctypes.string_at(m.bias+va-31,63)
        normalized=bytearray(raw)
        file=path.read_bytes()
        dyn=sections(file)[b".dynamic"]
        offsets=[]
        for i in range(dyn[5]//dyn[9]):
            tag,addend=struct.unpack_from("<QQ",file,dyn[4]+16*i)
            at=dyn[3]+16*i+8-(va-31)
            if tag in [0x6ffffef5,5,6] and 0<=at and at+8<=len(raw):
                loaded=struct.unpack_from("<Q",raw,at)[0]
                assert loaded==m.bias+addend
                struct.pack_into("<Q",normalized,at,loaded-m.bias)
                offsets.append([tag,at,addend])
        assert len(offsets)==3
        f=lib.dlsym(handle,symbol.encode())
        assert f and ctypes.CFUNCTYPE(ctypes.c_int)(f)()==42
        return (handle,m.bias,raw,bytes(normalized),offsets)
    base=inspect(original)
    repeat=inspect(original)
    foreign=inspect(original,True)
    edited=inspect(output)
    assert base==repeat
    for m in (foreign,edited):
        assert m[1]!=base[1] and m[2]!=base[2] and m[3:]==base[3:]
    return {"sameFileSameNamespaceSameHandle":True,"sameFileNewNamespaceRawEqual":False,
            "editedSameNamespaceRawEqual":False,"allImageRelativeBytesEqual":True,
            "pointerTagWindowIndexFileValue":base[4]}

def exported(stage,tiers,lean,env,digest):
    from overlap import WANTED,KEY,TARGET,observations,registration
    work=stage/"export"
    work.mkdir()
    sp.run([sys.executable,HERE.parents[1]/"make.py",work],cwd=RESEARCH.parent,check=True)
    geom=json.loads((work/"geometry.json").read_text())["all32"]
    source=work/"all32.so"
    assert digest(source.read_bytes())=="9f8ec847c047a70770288b370ada4e5bef5515c1d2c75a3193646788ff27b2c8"
    offer=work/"offer.so"
    harness=work/"Export.lean"
    harness.write_text("import AcquireWindow\n#eval show IO Unit from do\n"
        f"  SourceWindow.report (← IO.FS.readBinFile {json.dumps(str(source))}) "
        f"{json.dumps(WANTED)}.toUTF8 {json.dumps(KEY.decode())}.toUTF8 {geom['va']} 0 {json.dumps(str(offer))} (some 42)\n")
    proof=sp.check_output([lean,harness],cwd=work,env=env,text=True).strip()
    assert proof=="licensed 66256 bytes"
    old,call,path=observations(source,geom["va"],geom["export"])
    assert call==42 and path==geom["old"] and KEY in source.read_bytes() and KEY not in offer.read_bytes()
    dynamic=ctypes.CDLL(str(offer))
    symbol=ctypes.CDLL(None).dlsym
    symbol.argtypes=[ctypes.c_void_p,ctypes.c_char_p]
    symbol.restype=ctypes.c_void_p
    assert symbol(dynamic._handle,geom["export"].encode()) is None
    registrations=[registration(x) for x in [source,offer]]
    assert registrations[0][1]==[TARGET] and registrations[1][1]==[]
    result={"sourceSHA":digest(source.read_bytes()),"offeredSHA":digest(offer.read_bytes()),"sourceCertificate":proof,
            "va":geom["va"],"mask":0,"witness":42,"originalSymbol":geom["export"],"originalCall":call,
            "offeredSymbolFound":False,"originalAndOfferedRegistrations":registrations}
    for name,extra in [("Transaction",[]),("Run",["fallback"])]:
        dst=work/(name+".out")
        dst.write_bytes(b"previous")
        args=[lean,"--run",HERE/(name+".lean"),*extra,source,dst,WANTED,KEY.decode(),str(geom["va"]),"0"]
        r=sp.run(args,cwd=work,env=env,capture_output=True,text=True)
        assert r.returncode!=0 and "published search path or retained names differ from the request" in r.stderr
        assert dst.read_bytes()==b"previous"
        result[name]={"exit":r.returncode,"diagnostic":r.stderr.strip(),"destination":digest(dst.read_bytes())}
    return result

def run(w, cases, tiers, env, lean, prior, digest):
    from overlap import KEY, WANTED, observations
    stage=w/"reader"
    stage.mkdir()
    early=json.load(gzip.open(HERE.parents[2]/"ordinary-source/validator-source.json.gz"))
    (stage/"NoteMemoryView.lean").write_text(early["NoteMemoryView"])
    shutil.copyfile(HEADER,stage/"HeaderByte.lean")
    for name in NAMES[2:]:
        shutil.copyfile(HERE/(name+".lean"),stage/(name+".lean"))
    tiers=[stage,*tiers]
    env=env|{"LEAN_PATH":os.pathsep.join(map(str,tiers))}
    parent=json.load(gzip.open(next(p for p in HERE.parents if p.name=="bootstrap")/"bindings.json.gz"))
    rows=parent["modules"]|prior["build"]["recompiled"]
    new={}
    for name in NAMES:
        source=stage/(name+".lean")
        compiled=sp.check_output([lean,"-DwarningAsError=true","-DmaxHeartbeats=200000","-o",name+".olean",name+".lean"],
                                 cwd=stage,env=env,text=True)
        deps=sp.check_output([lean,"--deps",name+".lean"],cwd=stage,env=env,text=True).splitlines()
        direct=sorted({str(Path(f).relative_to(p).with_suffix("")).replace("/",".")
                       for f in deps for p in tiers if Path(f).is_relative_to(p)})
        content=source.read_bytes()
        new[name]={"source":digest(content),"physical":len(content.splitlines()),"nonblank":sum(bool(s.strip()) for s in content.splitlines()),
                   "direct":direct,"olean":digest((stage/(name+".olean")).read_bytes()),"compiled":compiled.strip()}
    sp.run([lean.with_name("leanchecker"),"AcquireWindow","FreeCell","Joined","Read"],cwd=stage,env=env,check=True)
    names=["reading_set","original_observers","freeCell","preferred_licensed","feasible_observers","certified"]
    audit=stage/"Axioms.lean"
    audit.write_text("import AcquireWindow\n"+"".join("#print axioms SourceWindow."+n+"\n" for n in names))
    axioms=sp.check_output([lean,audit],env=env,cwd=stage,text=True).strip()
    for line in axioms.splitlines():
        assert set(line.split("[",1)[1].rstrip("]").split(", ")) <= {"propext","Quot.sound","Classical.choice"}
    rows.update(new)
    def cost(roots):
        needed=set(roots)
        while diff:={d for n in needed for d in rows[n]["direct"]}-needed:
            needed.update(diff)
        return [len(needed),sum(rows[n]["physical"] for n in needed),sum(rows[n]["nonblank"] for n in needed),
                sum(len(rows[n]["direct"]) for n in needed)]
    costs={",".join(ns):cost(ns) for ns in [["Joined"],["FreeCell"],["AcquireWindow"],["Patchelf.Main","Run","Transaction","Original","AcquireWindow"]]}
    srcs={k:cases/(k+".so") for k in ("overlap","separated")}
    header=stage/"header.so"
    seed=bytearray(srcs["separated"].read_bytes())
    seed[482]=51
    header.write_bytes(seed)
    srcs["header"]=header
    # Same independent witness may be physically free or constrained by metadata.
    layout=[
        ("separated191","separated",482,191,None,True),("overlap191","overlap",482,191,None,False),
        ("separated127","separated",482,127,None,True),("overlap127","overlap",482,127,None,True),
        ("separated255","separated",482,255,None,False),("overlap255","overlap",482,255,None,False),
        ("header56","header",56,0,None,True),("header58","header",58,0,None,True),
        ("rowNeighbor","header",130857,0,None,False),("otherRow","header",130890,0,None,True),
        ("separated191-witness","separated",482,191,51,True),("separated0-witness","separated",482,0,42,True),
        ("overlap0-witness","overlap",482,0,42,True),("header56-witness","header",56,0,5,True),
        ("header58-witness","header",58,0,64,True),("header58-zero","header",58,0,0,False),
        ("rowNeighbor-witness","header",130857,0,0,False),("separated191-maskConflict","separated",482,191,42,False),
        ("separated191-retainsHash","separated",482,191,115,False)]
    lines=["import AcquireWindow","#eval show IO Unit from do"]
    for tag,origin,va,mask,witness,ok in layout:
        lines.extend(["  IO.println "+json.dumps(tag),
                      f"  SourceWindow.report (← IO.FS.readBinFile {json.dumps(str(srcs[origin]))}) "
                      f"{json.dumps(WANTED)}.toUTF8 {json.dumps(KEY.decode())}.toUTF8 {va} {mask} "
                      f"{json.dumps(str(stage/(tag+'.out')))} "+("none" if witness is None else f"(some {witness})")])
    test=stage/"Probe.lean"
    test.write_text("\n".join(lines)+"\n")
    output=sp.check_output([lean,"-DwarningAsError=true",test],cwd=stage,env=env,text=True).splitlines()
    assert len(output)==2*len(layout),output
    controls={}
    symbol=(KEY[1:]+b"-lib/path").decode()
    for j,(tag,origin,va,mask,witness,ok) in enumerate(layout):
        assert output[2*j]==tag and output[2*j+1].startswith("licensed" if ok else "refused")
        cert=stage/(tag+".out")
        assert cert.exists()==ok
        out=stage/(tag+".prepared")
        out.write_bytes(b"previous")
        cmd=sp.run([lean,"--run",HERE/"Transaction.lean",srcs[origin],out,WANTED,KEY.decode(),str(va),str(mask)],
                   cwd=stage,env=env,capture_output=True,text=True)
        r={"source":digest(srcs[origin].read_bytes()),"va":va,"mask":mask,"witness":witness,"qualifier":output[2*j+1],"publicationExit":cmd.returncode,
           "publicationDiagnostic":cmd.stderr.strip(),"destination":digest(out.read_bytes())}
        if ok:
            assert out.read_bytes()==cert.read_bytes() and cmd.returncode==0 and "preparedExact=true" in cmd.stdout
            win,call,path=observations(out,va,symbol)
            before,_,_=observations(srcs[origin],va,symbol)
            if tag=="otherRow":
                r["postLoader"]=dynamic_pointers(srcs[origin],out,va,symbol)
            else:
                assert win[:31]==before[:31] and win[32:]==before[32:] and (win[31]&mask)==(before[31]&mask),tag
            assert path==WANTED and call==42 and KEY not in out.read_bytes()
            r.update(publishedSHA=digest(cert.read_bytes()),path=path,call=call)
            if tag!="otherRow":
                r["nativeByte"]=win[31]
            if tag.endswith("0-witness"):
                assert win[31]==0 and witness==42
        elif tag in ("rowNeighbor","rowNeighbor-witness"):
            assert cmd.returncode!=0 and "changed enrolled package window" in cmd.stderr and out.read_bytes()==b"previous"
        elif witness is None:
            assert cmd.returncode!=0 and out.read_bytes()==b"previous"
        else:
            # Rejecting a poor *witness* leaves another suitable witness possible.
            assert cmd.returncode==0 and "preparedExact=true" in cmd.stdout
        controls[tag]=r
    return {"exportedName":exported(stage,tiers,lean,env,digest),"new":new,"costs":costs,"axioms":axioms,"controls":controls,"prior":digest((HERE/"verified.json").read_bytes())}
