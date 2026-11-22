"""Issue public SONAME and search-path requests and reopen every published package."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PROBE = HERE.parent/"last-role"/"replay.py"
NEW, OLD = "libwith-a-long-new-provider-name.so", "libsample.so"
PATH, PRIOR = "$ORIGIN/../lib/long-directory-name", "/original/long"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def requests():
    def row(src, label, name=None, path=None, force=False, reverse=False, extra=()):
        a = ["--set-soname", name] if name is not None else []
        b = ["--set-rpath", path] if path is not None else []
        return src, label, [*extra] + (["--force-rpath"] if force else []) + (b+a if reverse else a+b)
    for mode in ["rpath","runpath"]:
        force = mode=="rpath"
        for i,(sn,sp) in enumerate([(OLD,PATH),(NEW,PRIOR),(NEW,PATH),(OLD,PRIOR)]):
            yield row("base",mode+str(i),sn,sp,force)
        yield row("base",mode+"rev",NEW,PATH,force,True)
        yield row("base",mode+"dbg",NEW,PATH,force,extra=["--debug"])
        yield row("base",mode+"bare",path=PATH,force=force)
    for src in ["base","named-dead"]:
        for label,extra in [("so",[]),("sodbg",["--debug"]),("print-needed",["--print-needed"])]:
            yield row(src,label,NEW,extra=extra)
    yield row("named-dead","path-only",path=PATH,force=True)
    yield row("named-dead","mixed",NEW,PATH,True)
    yield row("named-dead","mixed-same",OLD,PATH,True)
    for label,sn,sp,force in [("identity",OLD,PRIOR,True),("retag",OLD,PRIOR,False),("both",NEW,PATH,True)]:
        yield row("duplicate",label,sn,sp,force)
    for label,force,rev in [("mixed",False,False),("rev",False,True),("force",True,False)]:
        yield row("needed-alias",label,"freshalias",PATH,force,rev)


def linked_roles(data):
    sh = struct.unpack_from("<Q", data, 40)[0]
    stride, count = struct.unpack_from("<HH", data, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, sh + stride*i) for i in range(count)]
    roles = []
    for section in sections:
        if section[1] != 6:  # SHT_DYNAMIC
            continue
        pool = sections[section[6]]
        assert pool[1] == 3
        strings = data[pool[4]:pool[4]+pool[5]]
        rows = []
        for tag, index in struct.iter_unpack("<QQ", data[section[4]:section[4]+section[5]]):
            if tag == 0:
                break
            if tag in (1, 14, 15, 29):
                rows.append([tag, strings[index:strings.index(0,index)].decode()])
        roles.append(rows)
    return roles


def cache_note(data):
    field = lambda fmt,i: struct.unpack_from(fmt,data,i)[0]
    sh=field("<Q",40); stride,n,names=struct.unpack_from("<HHH",data,58)
    start=field("<Q",sh+names*stride+24)
    result=[]
    for i in range(n):
        h=sh+i*stride
        if field("<I",h+4)!=7:continue
        p=start+field("<I",h)
        if data[p:data.index(0,p)]!=b".note.nixos.ldcache":continue
        begin,size=struct.unpack_from("<QQ",data,h+24)
        assert begin+size<=len(data)
        result.append(sha(data[begin:begin+size]))
    return result


def matrix(work,command,validator,env):
    hashes=json.loads((HERE/"fixtures.json").read_text())
    with tarfile.open(HERE/"fixtures.tar.gz") as archive:
        for name,h in hashes.items():
            data=archive.extractfile(name).read(); assert sha(data)==h
            target=work/name; target.parent.mkdir(exist_ok=True)
            target.write_bytes(data); target.chmod(0o755)
    def run(args,**kw):
        return subprocess.run(args,capture_output=True,timeout=60,env=kw.pop("env",env),**kw)
    def inspect(path, src):
        b=path.read_bytes()
        # Directly read PT_DYNAMIC, mapped DT_STRTAB, and the ordered registered rows.
        from runpy import run_path
        names=run_path(str(PROBE))["inspect"](path)[1]
        assert run([*validator,"validate",path]).returncode==0
        result=dict(file=sha(b),size=len(b),linked=linked_roles(b),rows=[[t,n] for t,_,n in names],cache=cache_note(b))
        if src=="needed-alias":
            q=run([sys.executable,"-IS",PROBE,"--probe",path],env={**env,"LD_LIBRARY_PATH":str(work/"deps")})
            q.check_returncode();result["opened"]=json.loads(q.stdout)
        else:
            result["main"]=run([path]).returncode
            q=run([sys.executable,"-c",
                   'import ctypes,sys;print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),"sampled").value)',path])
            q.check_returncode();result["opened"]=int(q.stdout)
        return result
    def trial(row):
        src,label,flags=row; f=work/src; before=f.read_bytes(); dest=work/(src+"-"+label+".out")
        dest.write_bytes(b"OLD"); dest.chmod(0o751)
        r=run([*command,*flags,"--output",dest,f])
        assert f.read_bytes()==before and (dest.stat().st_mode & 0o777)==0o751
        res=dict(src=src,label=label,argv=flags,code=r.returncode,stdout=r.stdout.decode(),
                 stderr=r.stderr.decode().replace(str(work),"$WORK"))
        if r.returncode:assert dest.read_bytes()==b"OLD"
        else:res["out"]=inspect(dest,src)
        return res
    rows=list(requests())
    origins={src:inspect(work/src,src) for src in sorted({src for src,*_ in rows})}
    with ThreadPoolExecutor(max_workers=2) as pool:
        results=list(pool.map(trial,rows))
    return dict(original=origins,cases=results)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument("--editor",type=Path)
    group.add_argument("--lean",type=Path)
    p.add_argument("--lib",type=Path)
    p.add_argument("--validator",type=Path,required=True)
    a=p.parse_args(); env=dict(os.environ)
    if bool(a.lib)!=bool(a.lean):p.error("--lean requires --lib")
    if a.lean:env["LEAN_PATH"]=str(a.lib.resolve())
    with tempfile.TemporaryDirectory(prefix="mixed-soname-path-") as temp:
        w=Path(temp)
        def native(file,label):
            file=file.resolve()
            if file.suffix==".zst":
                out=w/label
                subprocess.run(["zstd","-qd","-o",out,file],check=True)
                out.chmod(0o700);file=out
            return file
        validator=[native(a.validator,"validator")]
        cmd=[a.lean.resolve(),"--run",HERE/"Run.lean"] if a.lean else [native(a.editor,"editor")]
        answer=matrix(w,cmd,validator,env)
        answer["runtime"]=(dict(lean=sha(a.lean.read_bytes()),flagsSource=sha((a.lib/"Patchelf/CLI/Flags.lean").read_bytes()),
                                flagsInterface=sha((a.lib/"Patchelf/CLI/Flags.olean").read_bytes()))
                           if a.lean else dict(editor=sha(cmd[0].read_bytes())))
        print(json.dumps(answer,indent=2))
