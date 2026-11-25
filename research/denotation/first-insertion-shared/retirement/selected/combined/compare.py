"""Exercise the selected compound command at each refusal phase, with a real versioned provider."""
import argparse
import json
import os
import subprocess
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "shared"
prior = runpy.run_path(str(SHARED/"aligned.py"))
p = prior["p"]


def compare(work, editors, proof=None):
    package = work/"package"
    private = package/"private"
    private.mkdir(parents=True)
    soname = p["soname"]
    provider = private/soname
    system = p["support"]["libdir"]
    abi = p["support"]["directory"]
    p["run"](editors["selected"], "--set-soname",soname,"--output",provider,
             p["support"]["installed"].PROVIDERS["lib"])
    shutil.copyfile(p["HERE"]/"client.c", work/"client.c")
    history = json.loads((SHARED/"joint-alignment.json").read_text())
    path,flags = p["path"],p["flags"]
    requests = {"set":[path],"flag":[flags],"both":[path+flags],"reverse":[flags+path],
        "set-flag":[path,flags],"flag-set":[flags,path],"print":[["--print-rpath","--print-needed"]+flags+path],
        "needed":[["--print-needed"]+path+flags],"rpath":[["--print-rpath"]+path+flags],
        "force":[["--force-rpath"]+path+flags],"force-print":[["--print-rpath","--print-needed","--force-rpath"]+flags+path],
        "kept":[["--no-clobber-old-sections"]+path+flags]}
    results = {}
    def observe(target):
        (_,sec), = [x for x in abi(target.read_bytes())[3] if x[1][1]==6]
        ph,rows = p["support"]["table"](target)
        allowed = bool(any(t in (15,29) for t,_ in rows))
        supplies = [system] if allowed else [private,system]
        report = {"table":[sec[4],sec[3],sec[5],sec[8]],"program":[ph[2],ph[3],ph[5]],
                  "rows":rows[:2],"flags":[value for tag,value in rows if tag==0x6ffffffb],
                  "process":p["process"](target,supplies)}
        if allowed and report["flags"]:
            report["default"] = p["process"](target,[])
            provider.rename(work/"withdrawn")
            try: report["withdrawn"] = p["process"](target,supplies)
            finally: (work/"withdrawn").rename(provider)
            assert report["default"] == {"exit":127,"missing":"libc.so.6"}
            assert report["withdrawn"] == {"exit":127,"missing":soname}
        return report
    layouts = {"aligned":(256,32,0),"one-spare":(256,8,1),"full":(256,8,0),"ordinary":(8,8,0)}
    for label,(start,alignment,spare) in layouts.items():
        section = f".dynamic ALIGN({start}) : " + ("ALIGN(32) " if alignment==32 else "")
        (work/"layout.ld").write_text("SECTIONS { "+section+"{ *(.dynamic) } } INSERT AFTER .fini_array;\n")
        client=work/"client"
        p["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd",f"-Wl,--spare-dynamic-tags={spare}",
                 "-Wl,-T,layout.ld","client.c","-Lpackage/private","-l:"+soname,"-o",client.name,cwd=work)
        originals = {label:client}
        if label == "aligned":
            assert p["sha"](client) == history["source"]
            for val in (0,29,251):
                data = bytearray(client.read_bytes())
                data[p["geometry"](client)["offset"]-32] = val
                prefilled = work/"prefilled"
                prefilled.write_bytes(data)
                marked = work/f"marked-{val}"
                p["add_subscriber"](prefilled,marked,32)
                originals[f"prefix-{val}"] = marked
        for key,original in originals.items():
            record = {"source":p["sha"](original),"before":p["process"](original,[private]),"commands":{}}
            for role,exe in editors.items():
                commands = record["commands"][role] = {}
                for req,steps in requests.items():
                    parts = commands[req] = []
                    src=original
                    for i,argv in enumerate(steps):
                        target=package/f"out-{i}"
                        item=p["invoke"](exe,src,target,argv)
                        if "file" in item: item.update(observe(target))
                        parts.append(item)
                        if "error" in item: break
                        src=target
            base,new=record["commands"]["selected"],record["commands"]["candidate"]
            for req in requests:
                for old,after in zip(base[req],new[req],strict=False):
                    if "file" in old or "error" in after: assert old==after,(key,req,old,after)
            for role, commands in record["commands"].items():
                both=commands["both"][0]
                for observed in ["reverse","needed","rpath","print"]:
                    got=commands[observed][0]
                    assert (got.get("file"),got.get("error"))==(both.get("file"),both.get("error")),(key,role,observed)
                forced=commands["force"][0]
                force_print=commands["force-print"][0]
                assert (forced.get("file"),forced.get("error"))==(force_print.get("file"),force_print.get("error"))
            if key=="one-spare":
                assert "file" in base["set"][0] and "file" in base["flag"][0]
                assert "error" in base["both"][0] and "file" in new["both"][0]
                assert base["print"][0]["stdout"]==new["print"][0]["stdout"] and "libPz.so" in base["print"][0]["stdout"]
            if key=="aligned":
                assert base["print"][0]["stdout"]=="\n" and "error" in base["set"][0]
            if key=="aligned":
                expected=history["cases"]["joint"]
                for req,key2 in [("both","both"),("reverse","reverse"),("print","printed")]:
                    assert new[req][0]["file"]==expected[key2][0]["file"]
                    assert new[req][0]["process"]==expected[key2][0]["process"]
                    assert new[req][0]["stdout"]==expected[key2][0]["stdout"]
                    assert new[req][0]["table"] == [65760,4260064,448,32]
            if label=="aligned" and key.startswith("prefix-"):
                assert ("file" in new["both"][0])==(key!="prefix-0")
                if key!="prefix-0":
                    assert new["both"][0]["rows"][0][0]&255==int(key.split("-")[1])
            if proof is not None:
                editor=editors["candidate"].parents[3]
                paths=[proof,editor/".lake/build/lib/lean",editor/"proofs/.lake/build/lib/lean",
                    editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]
                target=work/"predicted"
                for suffix in [".runpath",".rpath"]: target.with_suffix(suffix).unlink(missing_ok=True)
                env=prior["k"]["d"]["ENV"] | {"LEAN_PATH":os.pathsep.join(map(str,paths)),
                    "JOINT_SOURCE":str(original),"JOINT_PREDICTED":str(target)}
                result=subprocess.run(["lean",HERE/"Predict.lean"],capture_output=True,text=True,env=env)
                assert result.returncode==0,(key,result.stdout,result.stderr)
                assert not result.stdout.strip(),(key,result.stdout)
                checks=record["source_prediction"]={}
                for suffix,cmd in [("runpath","both"),("rpath","force")]:
                    produced=target.with_suffix("."+suffix)
                    checks[suffix]={"qualified":produced.is_file()}
                    if produced.is_file():
                        predicted=p["sha"](produced)
                        checks[suffix]["file"]=predicted
                        if key!="ordinary": assert predicted==new[cmd][0].get("file"),(key,cmd,predicted,new[cmd])
                    if key=="aligned": assert produced.is_file()
            results[key]=record
    return {"natives":{key:p["sha"](val) for key,val in editors.items()},"packages":results}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("--legacy",type=Path)
    parser.add_argument("--proof",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-compound-package-") as tmp:
        binaries={"selected":args.selected.resolve(strict=True),"candidate":args.candidate.resolve(strict=True)}
        if args.legacy: binaries["legacy"]=args.legacy.resolve(strict=True)
        result=compare(Path(tmp),binaries,args.proof.resolve(strict=True) if args.proof else None)
        args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
