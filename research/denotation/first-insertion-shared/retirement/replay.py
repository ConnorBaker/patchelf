"""Compare first DYNAMIC rows placed before the original table on linked GNU packages."""
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
import tarfile

HERE = Path(__file__).resolve().parent
meaning = HERE.parent / "meaning"
h = runpy.run_path(str(meaning / "array-rows.py"))
support = h["h"]
src = support["s"]
selected = src["ROOT"] / "editor/.lake/build/bin/patchelf"
release = "9b821eb7745a95e4d90eab96832c42ed20ed2a608b0fd9dbe5dbd0c3266a880f"
paired = "eaa3e296e10805acbaa57e131d409f22e9366d39d54a34db0f8d4fc5a8f69c47"
path = ["--set-rpath", "$ORIGIN/private"]
flags = ["--no-default-lib"]
soname = support["installed"].SONAME


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def run(*args, cwd=None, env=None, check=True):
    return subprocess.run(args, cwd=cwd, env=env, capture_output=True, check=check)


def geometry(file):
    dynamic, rows = support["table"](file)
    sections = support["directory"](file.read_bytes())[3]
    end = max(s[4]+s[5] for _,s in sections if s[1]!=8 and s[5] and s[4]+s[5]<=dynamic[2])
    return {"offset": dynamic[2], "va": dynamic[3], "length": dynamic[5], "gap": dynamic[2]-end,
            "spare_rows": dynamic[5]//16-len(rows)}


def add_subscriber(original, output, before, symbol=b"client.c"):
    """Name a byte in the mapping gap as an absolute STT_OBJECT in the static symbol table."""
    data = bytearray(original.read_bytes())
    sections = dict(support["directory"](data)[3])
    sym, = [s for s in sections.values() if s[1]==2]
    strings = sections[sym[6]]
    matches = []
    for offset in range(sym[4],sym[4]+sym[5],sym[9]):
        name, info = struct.unpack_from("<IB", data, offset)
        if info==4 and data[strings[4]+name:].split(b"\0",1)[0] == symbol:
            matches.append(offset)
    slot, = matches
    addr = geometry(original)["va"]-before
    struct.pack_into("<BBHQQ", data, slot+4, 1, 0, 0xfff1, addr, 1)
    output.write_bytes(data)
    output.chmod(0o755)
    return addr


def invoke(exe, source, output, argv):
    output.write_bytes(b"original destination")
    r = run(exe,*argv,"--output",output,source,check=False)
    if r.returncode:
        assert r.returncode==1 and output.read_bytes()==b"original destination"
        return {"error":r.stderr.decode().strip(), "stdout":r.stdout.decode()}
    output.chmod(0o755)
    return {"file":sha(output), "stdout":r.stdout.decode(), "geometry":geometry(output)}


def process(program, search):
    env = {"LC_ALL":"C"}
    if search: env["LD_LIBRARY_PATH"]=":".join(map(str,search))
    result = run(program,env=env,check=False)
    if result.returncode==127:
        for name in ("libc.so.6",soname):
            if (name + ": cannot open shared object file").encode() in result.stderr:
                return {"missing":name,"exit":127}
        raise AssertionError(result.stderr)
    assert result.returncode==0 and result.stdout.startswith(b"1.3.2 anchor\n"), result
    return result.stdout.decode().splitlines()[1]


def compare(work, editors, guarded=False):
    original_editor=editors["selected"]
    package=work/"installed"
    package.mkdir()
    private=package/"private"
    private.mkdir()
    provider=support["installed"].PROVIDERS["lib"]
    run(original_editor,"--set-soname",soname,"--output",private/soname,provider)
    shutil.copyfile(HERE/"client.c",work/"client.c")
    result={"nix_zlib":[sha(provider),sha(private/soname)],"cases":{}}
    libc=Path(support["libdir"])
    for alignment,spare in [(8,0),(256,0),(256,1)]:
        (work/"layout.ld").write_text(f"SECTIONS {{ .dynamic ALIGN({alignment}) : {{ *(.dynamic) }} }} INSERT AFTER .fini_array;\n")
        original=work/"client"
        run("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd",f"-Wl,--spare-dynamic-tags={spare}",
            "-Wl,-T,layout.ld","client.c","-Linstalled/private","-l:"+soname,"-o",original.name,cwd=work)
        case={"original":sha(original),"geometry":geometry(original),"before":process(original,[private]),"commands":{}}
        assert case["geometry"]["spare_rows"]==spare and (case["geometry"]["gap"]>=32)==(alignment==256)
        assert b"uncompress2@ZLIB_1.2.9" in run("readelf","-sW",original).stdout
        result["cases"][f"align-{alignment}-spare-{spare}"]=case
        for label,editor in editors.items():
            runs={}
            for op,steps in [("path",[path]),("flags",[flags]),("both",[path+flags]),
                             ("reverse_argv",[flags+path]),("print",[["--print-rpath"]+path+flags]),
                             ("path_then_flags",[path,flags]),("flags_then_path",[flags,path])]:
                current=original
                for i,argv in enumerate(steps):
                    output=package/("app" if i==len(steps)-1 else "intermediate")
                    delivered=invoke(editor,current,output,argv)
                    if "error" in delivered: break
                    current=output
                if "file" in delivered:
                    moved=package.rename(work/"moved")
                    private=moved/"private"
                    app=moved/"app"
                    supplied=[private,libc] if op=="flags" else [libc]
                    delivered["running"]=process(app,supplied)
                    ordinary=[private] if op=="flags" else []
                    delivered["normal"]=process(app,ordinary)
                    if op!="path":
                        assert delivered["normal"]=={"missing":"libc.so.6","exit":127}
                    (private/soname).rename(work/"provider")
                    delivered["withdrawn"]=process(app,supplied)
                    assert delivered["withdrawn"]=={"missing":soname,"exit":127}
                    (work/"provider").rename(private/soname)
                    moved.rename(package)
                    private=package/"private"
                runs[op]=delivered
            case["commands"][label]=runs
            if "file" in runs["both"]:
                assert runs["both"]["file"]==runs["print"]["file"]==runs["reverse_argv"]["file"]
                assert runs["print"]["stdout"]=="\n"
        if alignment==256 and spare==0 and "prefix" in editors:
            exe=editors["prefix"]
            result["subscribers"]={}
            for before in (16,32,33):
                enrolled=work/"enrolled"
                addr=add_subscriber(original,enrolled,before)
                before_run=process(enrolled,[private])
                edits={}
                for op,argv in [("path",path),("flags",flags),("both",path+flags)]:
                    o=package/"app"; item=invoke(exe,enrolled,o,argv)
                    if "file" in item: item["running"]=process(o,[private,libc])
                    edits[op]=item
                assert ("file" in edits["path"])==(before!=16)
                assert ("file" in edits["both"])==(before==33)
                assert ("file" in edits["flags"])==(before!=16)
                result["subscribers"][str(before)]={"source":sha(enrolled),"address":addr,"before":before_run,"edits":edits}
            if "joint" in editors:
                result["joint_subscribers"]={}
                for distance in (16,32):
                    for byte in (0,29,251):
                        raw=bytearray(original.read_bytes())
                        raw[geometry(original)["offset"]-distance]=byte
                        prefilled=work/"prefilled"
                        prefilled.write_bytes(raw)
                        enrolled=work/"joint-subscriber"
                        add_subscriber(prefilled,enrolled,distance)
                        before_run=process(enrolled,[private])
                        trial={}
                        for label,editor in (("single",exe),("joint",editors["joint"])):
                            trials={}
                            for name,argv in (("both",path+flags),("reverse",flags+path),("print",["--print-rpath"]+path+flags),
                                              ("needed",["--print-needed"]+path+flags),("print_and_needed",["--print-rpath","--print-needed"]+path+flags)):
                                out=package/"app"
                                item=invoke(editor,enrolled,out,argv)
                                if "file" in item:
                                    item["running"]=process(out,[libc])
                                    assert process(out,[])=={"missing":"libc.so.6","exit":127}
                                trials[name]=item
                            trial[label]=trials
                        j=trial["joint"]
                        if byte:
                            assert j["both"]["file"]==j["reverse"]["file"]==j["print"]["file"]
                            assert j["print"]["stdout"]=="\n"
                            assert "same_slot=1 path=0/1 flags=0/2048" in j["both"]["running"]
                            actual=j["both"]["running"].split("prefix=")[1].split("/")
                            assert int(actual[distance//16-1])==byte
                        else:
                            assert "error" in j["both"]
                        for opt in ("needed","print_and_needed"):
                            if guarded or not byte:
                                assert trial["single"][opt]==j[opt]
                            else:
                                assert j[opt]["file"]==j["both"]["file"]
                                expected=("\n" if opt=="print_and_needed" else "")+run(editors["joint"],"--print-needed",enrolled).stdout.decode()
                                assert j[opt]["stdout"]==expected
                        result["joint_subscribers"][f"{distance}-{byte}"]={"source":sha(enrolled),"before":before_run,"commands":trial}
                result["paired_subscribers"]={}
                for near in ([] if guarded else [29,251]):
                    for far in (29,251):
                        raw=bytearray(original.read_bytes())
                        for distance,byte in [(16,near),(32,far)]: raw[geometry(original)["offset"]-distance]=byte
                        prefilled=work/"prefilled"
                        prefilled.write_bytes(raw)
                        near_only,both=work/"near_only",work/"both_subscribers"
                        add_subscriber(prefilled,near_only,16)
                        add_subscriber(near_only,both,32,b"crt1.o")
                        before_run=process(both,[private])
                        decisions={}
                        for label in ("prefix","joint"):
                            editor=editors[label]
                            decisions[label]={}
                            for case_name,argv in [("bare",path+flags),("queried",["--print-rpath","--print-needed"]+flags+path)]:
                                out=package/"app"
                                item=invoke(editor,both,out,argv)
                                if "file" in item:
                                    item["running"]=process(out,[libc])
                                    assert process(out,[])=={"missing":"libc.so.6","exit":127}
                                    assert f"prefix={near}/{far}" in item["running"]
                                decisions[label][case_name]=item
                        answers=decisions["joint"]
                        assert ("file" in answers["bare"])==(near!=far)
                        if near!=far: assert answers["bare"]["file"]==answers["queried"]["file"]
                        else: assert "error" in answers["queried"]
                        result["paired_subscribers"][f"{near}-{far}"]={"source":sha(both),"before":before_run,"commands":decisions}
            result["matching_subscribers"]={}
            for byte in (29,251):
                raw=bytearray(original.read_bytes())
                raw[geometry(original)["offset"]-16]=byte
                prefilled=work/"prefilled"
                prefilled.write_bytes(raw)
                enrolled=work/"matched"
                addr=add_subscriber(prefilled,enrolled,16)
                before_run=process(enrolled,[private])
                decisions={}
                for name,steps in [("path",[path]),("flags",[flags]),("both",[path+flags]),
                                   ("reverse_argv",[flags+path]),("flags_then_path",[flags,path])]:
                    current=enrolled
                    for i,args in enumerate(steps):
                        out=package/("app" if i==len(steps)-1 else "intermediate")
                        item=invoke(exe,current,out,args)
                        if "error" in item: break
                        current=out
                    if "file" in item: item["running"]=process(out,[private,libc])
                    decisions[name]=item
                expected=set() if byte==29 else {"flags","flags_then_path"}
                assert {k for k,v in decisions.items() if "file" in v}==expected, (byte,decisions)
                result["matching_subscribers"][str(byte)]={"source":sha(enrolled),"address":addr,
                    "before":before_run,"edits":decisions}
    return result


def build(work, audit=True):
    editor=work/"editor"
    native=support["build"](work,True)
    env=os.environ | {"PATH":str(src["h"]["SDK"])+":"+os.environ["PATH"]}
    def apply(patch):
        run("patch","-s","-p1","-i",patch,cwd=editor)
        run("lake","build","patchelf",cwd=editor,env=env)
    apply(meaning/"array-rows.patch")
    assert sha(native)==paired
    copy=work/"paired"
    shutil.copyfile(native,copy)
    copy.chmod(0o755)
    apply(HERE/"anchored-prefix.patch")
    if audit: run(sys.executable,"-B",meaning/"audit.py",editor)
    return copy,native


def reference(work):
    original_editor=selected
    if not original_editor.is_file() or sha(original_editor)!=release:
        archive=work/"reference"
        archive.mkdir()
        data=run("git","archive","10bfd8e4e809cff2f68263ddd231ad6f2e920dca","editor",cwd=src["ROOT"]).stdout
        with tarfile.open(fileobj=io.BytesIO(data)) as tree: tree.extractall(archive,filter="data")
        env=os.environ | {"PATH":str(src["h"]["SDK"])+":"+os.environ["PATH"]}
        run("lake","build","patchelf",cwd=archive/"editor",env=env)
        original_editor=archive/"editor/.lake/build/bin/patchelf"
    assert sha(original_editor)==release
    return original_editor


def replay(work, pair, prefix):
    assert sha(pair)==paired
    original_editor=reference(work)
    measured=h["cost"](prefix)
    checks=compare(work,{"selected":original_editor,"paired":pair,"prefix":prefix})
    for name,case in checks["cases"].items():
        labels=case["commands"]
        assert labels["selected"]==labels["paired"]
        for op,result in labels["selected"].items():
            assert ("file" in result)==(name.startswith("align-8-") or
                name.endswith("spare-1") and op in ("path","flags"))
        for result in labels["prefix"].values():
            assert ("file" in result)==name.startswith("align-256-")
    return {"native":{k:measured[k] for k in ("sha256","lines","source_bytes")},
            "patch":sha(HERE/"anchored-prefix.patch"),"prior":paired,"selected":release,"package":checks}


def upstream(work):
    checkout=work/"upstream"
    checkout.mkdir()
    revision=src["h"]["SHA"]
    for file in ("patchelf.cc","patchelf.h","elf.h"):
        (checkout/file).write_bytes(run("git","show",revision+":src/"+file,cwd=src["ROOT"]).stdout)
    run("c++","-std=c++17","-O1","patchelf.cc","-o","patchelf",cwd=checkout)
    exe=checkout/"patchelf"
    cases=compare(work,{"selected":reference(work),"upstream":exe})
    for case in cases["cases"].values():
        del case["commands"]["selected"]
        assert case["commands"]["upstream"]["both"]["running"].startswith("debug=0/1 same_slot=0 path=0/1 flags=0/2048")
    return {"source":revision,"native":sha(exe),"package":cases}


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-previous-row-") as scratch:
        work=Path(scratch)
        if sys.argv[1:]==["--upstream"]:
            report=upstream(work)
        else:
            if len(sys.argv)==3: args=[Path(arg).resolve(strict=True) for arg in sys.argv[1:]]
            else: args=build(work)
            report=replay(work,*args)
        print(json.dumps(report,indent=2))
