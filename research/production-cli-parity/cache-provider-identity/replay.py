"""Compare two real providers with identical keys and distinct function results."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()

def notes(data):
    assert data[:6] == b"\x7fELF\x02\x01"
    start,=struct.unpack_from("<Q",data,32)
    stride,count=struct.unpack_from("<HH",data,54)
    ph=[struct.unpack_from("<II6Q",data,start+i*stride) for i in range(count)]
    result=[]
    for k,_,file,va,_,fs,ms,align in ph:
        if k!=4: continue
        # Only use the unambiguous, entirely file-backed readable LOADs in these fixtures.
        matches=[t for t in ph if t[0]==1 and t[1]&4 and t[3]<=va and va+ms<=t[3]+t[5]]
        assert len(matches)==1 and file==matches[0][2]+va-matches[0][3] and fs==ms
        pos=file
        align=max(4,align)
        while pos+12<=file+fs:
            namesz,descsz,ty=struct.unpack_from("<III",data,pos)
            desc=file+((pos-file+12+namesz+align-1)//align)*align
            assert desc+descsz<=file+fs
            if ty==0x63a86cb6 and data[pos+12:pos+12+namesz]==b"NixOS\0":
                raw=data[desc:desc+descsz]
                assert raw.endswith(b"\0\0")
                result.append({"address":va+pos-file,"hash":hashlib.sha256(raw).hexdigest(),
                               "fields":raw[:-2].decode().split("\0")})
            pos=file+((desc-file+descsz+align-1)//align)*align
    return result


def hide(data):
    old=b".note.nixos.ldcache\0";new=b".note.nixos.hidden0\0"
    sh=struct.unpack_from("<Q",data,40)[0]
    stride,_,idx=struct.unpack_from("<HHH",data,58)
    pos,size=struct.unpack_from("<QQ",data,sh+stride*idx+24)
    i=data.index(old,pos,pos+size)
    assert data.count(old)==1
    ret=data[:i]+new+data[i+len(old):]
    assert len(ret)==len(data) and notes(ret)==notes(data)
    return ret


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("candidate","upstream","loader","libc","out"):
        p.add_argument("--"+k,required=True,type=Path)
    a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
    stage=Path(tempfile.mkdtemp(dir=a.out.resolve(),prefix="cache-worlds-"))
    def cmd(*argv, text=None):
        return subprocess.run(argv,input=text,text=True,check=True,capture_output=True,timeout=25,cwd=stage).stdout
    aliases=("libalias.so","libmark.so")
    stores=[]
    for suffix,pair in (("A",(35,37)),("B",(88,91))):
        loc=stage/("patchelf-cache-providers-"+suffix);loc.mkdir()
        for key,val in zip(aliases,pair,strict=True):
            cmd("cc","-nostdlib","-shared","-fPIC","-x","c","-",f"-Wl,-soname,{key}","-o",loc/key,
                text=f"int marker(void){{return {val};}}\n")
        stores.append(Path(cmd("nix-store","--add",loc).strip()))
    sa,sb=stores
    src=stage/"librequest.so"; cached=stage/"cached"; hidden=stage/"hidden"
    cmd("cc","-nostdlib","-shared","-fPIC","-x","c","-","-L"+str(sa),"-Wl,--no-as-needed,-l:libalias.so,-l:libmark.so",
        "-Wl,-rpath,"+str(sa)+",-soname,librequest.so","-o",src,
        text="extern int marker(void); int request(void){return marker();} void *resolved(void){return (void *)marker;}\n")
    app=stage/"app"
    cmd("cc","-x","c","-","-L"+str(stage),"-lrequest","-Wl,-rpath,$ORIGIN,-rpath-link,"+str(sa),"-ldl","-o",app,
        text='#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\nextern int request(void); extern void *resolved(void); int main(void){Dl_info i;if(!dladdr(resolved(),&i))return 2;printf("%d\\n%s\\n",request(),i.dli_fname);return 0;}\n')
    pristine=stage/"original";shutil.copyfile(src,pristine)
    cmd(a.upstream,"--build-resolution-cache","--output",cached,pristine)
    hidden.write_bytes(hide(cached.read_bytes()))
    def execute(file,override=False):
        shutil.copyfile(file,src)
        ldpath=str(a.libc)+(os.pathsep+str(sb) if override else "")
        q=subprocess.run([a.loader,"--inhibit-cache","--library-path",ldpath,app],
            env={"LC_ALL":"C","LD_DEBUG":"libs"},capture_output=True,timeout=15,text=True)
        assert q.returncode==0,(file,q.stderr[-600:])
        val,lib=q.stdout.strip().splitlines()
        return dict(value=int(val),provider=lib,
                    cache_hits=[s.strip() for s in re.findall(r"trying cached file=([^\n]+)",q.stderr) if any(s.startswith(str(d)+"/") for d in stores)])
    expected=notes(cached.read_bytes())
    assert len(expected)==1 and all(str(sa/key) in [t.lstrip("=") for t in expected[0]["fields"]] for key in aliases)
    before=execute(hidden)
    assert before["value"]==35 and before["provider"]==str(sa/aliases[0])
    records=[]
    operations={"path":['--set-rpath',sb],"needed":['--replace-needed',*aliases],
                "both":['--set-rpath',sb,'--replace-needed',*aliases]}
    for action,options in operations.items():
        for label,tool in (("lean",a.candidate),("C",a.upstream)):
            for mode,source in (("plain",pristine),("canonical",cached),("hidden",hidden),("regenerated",pristine)):
                target=stage/(action+label+mode)
                result=subprocess.run([tool,*options,"--output",target,source],capture_output=True,text=True)
                if result.returncode:
                    records.append(dict(action=action,writer=label,mode=mode,status=result.returncode,diagnostic=result.stderr.strip()))
                    continue
                if mode=="regenerated":
                    tmp=stage/(target.name+".cached")
                    cmd(a.upstream,"--build-resolution-cache","--output",tmp,target)
                    shutil.copyfile(tmp,target)
                path=cmd(a.upstream,"--print-rpath",target).strip()
                needed=cmd(a.upstream,"--print-needed",target).splitlines()
                assert path==str(sa if action=="needed" else sb)
                assert needed==([aliases[1]]*2 if action!="path" else list(aliases))
                row=dict(action=action,writer=label,mode=mode,status=0,runpath=path,needed=needed,
                         source=digest(source),output=digest(target),notes=notes(target.read_bytes()),actual=execute(target))
                if mode=="hidden":row["environment_override"]=execute(target,True)
                records.append(row)
    assert hidden.read_bytes()==hide(cached.read_bytes())
    for action,good in (("path",88),("needed",37),("both",91)):
        for writer in ("lean","C"):
            for mode in ("plain","canonical","regenerated"):
                row,=[r for r in records if (r['action'],r['writer'],r['mode'])==(action,writer,mode)]
                assert row['actual']['value']==good,row
    for row in records:
        action=row["action"];mode=row["mode"]
        value=row["actual"]["value"]
        key=aliases[0 if action=="path" else 1]
        selected=sa if mode=="hidden" or action=="needed" else sb
        assert row["actual"]["provider"]==str(selected/key),row
        if mode=="hidden":
            assert value==(35 if action=="path" else 37)
            assert row["environment_override"]["provider"]==str(sb/key)
            assert not row["environment_override"]["cache_hits"]
            assert row["notes"][0]["fields"]==expected[0]["fields"]
            assert str(sa/key) in row["actual"]["cache_hits"]
        elif mode=="regenerated":
            assert len(row["notes"])==1 and str(selected/key) in row["actual"]["cache_hits"]
        else:
            assert not row["notes"] and not row["actual"]["cache_hits"]
    additional=[]
    for label,tool in (("lean",a.candidate),("C",a.upstream)):
        dest=stage/("unstable-"+label)
        cmd(tool,"--set-rpath","/nonstore:"+str(sb),"--output",dest,hidden)
        seen=execute(dest)
        assert notes(dest.read_bytes()) and seen["value"]==88 and not seen["cache_hits"]
        additional.append(dict(case="unstable-runpath",writer=label,observed=seen,notes=notes(dest.read_bytes())))
        late=stage/("rebuild-hidden-"+label);old=stage/("both"+label+"hidden")
        run=subprocess.run([tool,"--build-resolution-cache","--output",late,old],capture_output=True,text=True)
        row=dict(case="build-on-hidden",writer=label,rc=run.returncode)
        if run.returncode:row["diagnostic"]=run.stderr.strip()
        else:
            row.update(observed=execute(late),notes=notes(late.read_bytes()))
            assert len(row["notes"])==2 and row["notes"][0]["fields"]==expected[0]["fields"]
            assert str(sb/aliases[1]) in row["notes"][1]["fields"][1]
            assert row["observed"]["value"]==37 and row["observed"]["provider"]==str(sa/aliases[1])
        assert run.returncode==0
        additional.append(row)
    result={"tools":{k:digest(getattr(a,k)) for k in ("candidate","upstream","loader")},
            "source":digest(pristine),"cached":digest(cached),"hidden":digest(hidden),"original_note":expected,
            "providers":{str(d/key):digest(d/key)for d in stores for key in aliases},"rows":records,"before":before,"additional":additional,"libc":digest(a.libc/"libc.so.6"),"cc":cmd("cc","--version").splitlines()[0]}
    (stage/"result.json").write_text(json.dumps(result,indent=2)+"\n");print(stage/"result.json")
if __name__=="__main__":main()
