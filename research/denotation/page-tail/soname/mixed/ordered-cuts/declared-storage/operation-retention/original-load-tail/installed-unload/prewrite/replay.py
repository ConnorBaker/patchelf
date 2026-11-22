"""Predict source LOAD-tail values from ordinary ADD layouts, then check the real Main."""
import argparse
from ctypes import CDLL, c_int
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = "52a1d5c0cbffb3596c7f0636cb1af8e131e00eb77ff92d1353057d5161d420d3"
BASE = "301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8"
REQUEST = "$ORIGIN/../lib/long-directory-name"
DIGEST = lambda data: sha256(data).hexdigest()


def run(args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kwargs).stdout.strip()


def bindings(prefix):
    parent = json.load(gzip.open(HERE.parents[3]/"normal-native-d11194a45/main.json.gz"))
    families = json.load(gzip.open(HERE.parents[2]/"typed-add/bindings.json.gz"))
    [current] = [f for f in families.values() if f["revision"]=="7558cd19ac1d9c07e70bc164912b93579b90c236"]
    changed = current["changed"]
    roster = parent["modules"] | changed
    for module, spec in roster.items():
        for suffix, expected in spec["facets"].items():
            path = prefix / (module.replace(".", "/") + suffix)
            assert DIGEST(path.read_bytes()) == expected, path
    return {"modules":len(roster),"facets":sum(len(spec["facets"]) for spec in roster.values())}


def directory(data):
    at, = struct.unpack_from("<Q",data,40)
    width, count, names = struct.unpack_from("<HHH",data,58)
    entries = [struct.unpack_from("<IIQQQQIIQQ",data,at+i*width) for i in range(count)]
    strings = entries[names][4]
    return {data[strings+e[0]:].split(b"\x00",1)[0].decode(): (at+i*width,e)
            for i,e in enumerate(entries)}


def debuglink(data):
    _, entry = directory(data)[".gnu_debuglink"]
    return data[entry[4]:entry[4]+entry[5]]


def loads(data):
    at, = struct.unpack_from("<Q",data,32)
    width, count = struct.unpack_from("<HH",data,54)
    return [[p[2],p[3],p[5],p[6],p[1]] for i in range(count)
            if (p:=struct.unpack_from("<IIQQQQQQ",data,at+i*width))[0]==1]


def originals(src):
    yield "stock", src
    rows = directory(src)
    row, entry = rows[".gnu_debuglink"]
    original, length = entry[4:6]
    new = 0x1a000
    assert (original,length) == (0x200a0,52) and not entry[2] & 2
    assert not any(src[new:new+length])
    assert all(new+length <= q[4] or q[4]+q[5] <= new for _,q in rows.values() if q[1] != 8)
    assert all(new+length <= off or off+n <= new for off,_,n,_,_ in loads(src))
    for label, b in [("gap-zero",0),("gap-odd",0x41),("gap-even",0x42)]:
        data = bytearray(src)
        data[new:new+length] = debuglink(src)
        data[original:original+length] = bytes(length)
        data[original] = b
        struct.pack_into("<Q",data,row+24,new)
        assert debuglink(data) == debuglink(src)
        yield label,bytes(data)


def collect(tmp, args):
    assert os.uname().machine=="aarch64" and os.sysconf("SC_PAGE_SIZE")==4096
    src = args.libz.read_bytes()
    assert DIGEST(src)==SOURCE
    env = dict(os.environ, PATH=str(args.lean.parent)+os.pathsep+os.environ["PATH"], LEAN_PATH=os.pathsep.join(map(str,[tmp,args.prefix])))
    version = run([args.lean,"--version"])
    assert "4.29.1" in version
    bound = bindings(args.prefix)
    for name in ["LoadTail","Point","Forecast"]:
        source = (HERE if name=="Forecast" else HERE.parents[1])/(name+".lean")
        shutil.copyfile(source,tmp/source.name)
        run([args.lean,"-DwarningAsError=true","-o",name+".olean",source.name],cwd=tmp,env=env)
    run([args.lean.parent/"leanchecker","Forecast"],env=env,cwd=tmp)
    audit = run([args.lean,"-DwarningAsError=true",HERE/"Audit.lean"],env=env,cwd=tmp)
    d111 = tmp/"d111"
    with d111.open("wb") as dest:
        subprocess.run(["zstd","-qdc",args.archives/BASE/"patchelf.zst"],check=True,stdout=dest)
    assert DIGEST(d111.read_bytes())==BASE
    d111.chmod(0o700)
    (tmp/"MainOnly.lean").write_text("import Patchelf.Main\n")
    (tmp/"bin").mkdir()
    (tmp/"lib").mkdir()
    run(["cc","-shared","-fPIC","-xc","-","-o",tmp/"lib/long-directory-name"],
        input="int package_observation = 917;")
    run(["cc","-Wall","-Wextra","-Werror",HERE.parent/"unload.c","-ldl","-o",tmp/"observe"])
    report = {}
    for label, data in originals(src):
        path = tmp/"bin"/label
        path.write_bytes(data)
        assert run([tmp/"observe",path])=="1.3 cbf43926 0000000000000000 1"
        requests = [("provider",REQUEST)] + ([("duplicate","libc.so.6")] if label=="stock" else [])
        for key, request in requests:
            out = tmp/"bin"/(label+"-"+key)
            forecast = run([args.lean,"-DwarningAsError=true","--run",HERE/"Probe.lean",request,path,out],
                           cwd=tmp,env=env)
            public = out.with_suffix(".current")
            baseline = out.with_suffix(".d111")
            run([args.lean,"--run","MainOnly.lean","--add-needed",request,"--output",public,path],cwd=tmp,env=env)
            run([d111,"--add-needed",request,"--output",baseline,path])
            result = out.with_suffix(".prewrite").read_bytes()
            assert public.read_bytes()==result
            assert baseline.read_bytes()==out.with_suffix(".ordinary").read_bytes()
            assert (baseline.read_bytes()==result)==(label!="stock")
            assert f"compactEligible={str(label!='stock').lower()}" in forecast
            endpoints = {}
            for flavor in ["ordinary","separate","current"]:
                actual = out.with_suffix("."+flavor)
                image = actual.read_bytes()
                assert debuglink(image) == debuglink(src)
                needed = re.findall(r"\(NEEDED\).*?\[(.*?)\]",run(["readelf","-dW",actual]))
                assert needed==[request,"libc.so.6","ld-linux-aarch64.so.1"]
                before = run([tmp/"observe",actual])
                expected = "3931363035353639 0" if label=="stock" and flavor=="ordinary" else "0000000000000000 1"
                assert before=="1.3 cbf43926 "+expected
                provider = None
                if key=="provider":
                    provider = int(run([sys.executable,__file__,"--provider",actual]))
                    assert provider==917
                endpoints[flavor] = {"sha256":DIGEST(image),"size":len(image),
                    "load_offset_va_filesz_memsz_flags":loads(image),"needed":needed,
                    "version_crc_guard_finalizers":before,"packageProvider":provider}
            report[label+"-"+key] = {"source":DIGEST(data),"forecast":forecast.splitlines()[:4],
                "compactChosen":label!="stock","endpoints":endpoints}
    return {"sdk":version,"base":BASE,"current":"7558cd19ac1d9c07e70bc164912b93579b90c236",
            "bound":bound,"audit":audit,"debuglink52BytesSHA256":DIGEST(debuglink(src)),"runs":report}


if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1]=="--provider":
        print(c_int.in_dll(CDLL(sys.argv[2]),"package_observation").value)
    else:
        p=argparse.ArgumentParser(description=__doc__)
        for arg in ["lean","prefix","archives","libz"]:
            p.add_argument(arg,type=lambda s:Path(s).resolve())
        with tempfile.TemporaryDirectory(prefix="libz-forecast-") as d:
            print(json.dumps(collect(Path(d),p.parse_args()),indent=2))
