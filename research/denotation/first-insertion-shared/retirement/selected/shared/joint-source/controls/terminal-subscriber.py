"""Compare the static subscriber at the old terminator with its unchanged neighbor."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
c=runpy.run_path(str(HERE/"check.py"))
p=c["p"]


def readings(app,original,address,private):
    ph,rows=p["support"]["table"](app)
    src_ph,src_rows=p["support"]["table"](original)
    original_tag=src_ph[3]+(len(src_rows)-1)*16
    active_tag=ph[3]+(len(rows)-1)*16
    env={"LD_LIBRARY_PATH":str(private)+":"+p["support"]["libdir"],"LC_ALL":"C"}
    args=["gdb","-nx","-batch","-iex","set debuginfod enabled off","-ex","set disable-randomization off","-ex","start",
          "-ex",f'printf "fixed-row %d %d %d\\n", *(unsigned char *){address}, *(unsigned char *){original_tag}, *(unsigned char *){active_tag}',"--args",app]
    r=p["run"](*args,env=env)
    m=re.search(r"^fixed-row (\d+) (\d+) (\d+)$",r.stdout.decode(),re.M)
    assert m and int(m[3])==0
    return dict(file=p["sha"](app),original_tag=original_tag,active_tag=active_tag,subscriber=address,
                subscribed_byte=int(m[1]),old_tag_byte=int(m[2]),stop=list(rows[-1]),
                debugger=c["debugger"](app,original,private,p["support"]["libdir"]),
                guest=p["process"](app,[private,p["support"]["libdir"]]))


def check(work,editor):
    exe=editor/".lake/build/bin/patchelf"
    base=c["prepare"](work,exe)["fixed-2"]
    _,rs=p["support"]["table"](base)
    sdk=c["aligned"]["k"]["d"]["SDK"]
    env=os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(editor/".lake/build/lib/lean")}
    results={}
    for delta in (0,1):
        src=work/"originals"/("subscriber-"+str(delta))
        address=p["add_subscriber"](base,src,-(16*(len(rs)-1)+delta))
        src.chmod(0o555)
        pkg=work/"package"
        mid=pkg/("mid-"+str(delta))
        out=pkg/("terminal-"+str(delta))
        other=pkg/("preceding-"+str(delta))
        cli=[sdk/"lean","--run",HERE/"terminal.lean"]
        terminal=p["run"](*cli,src,mid,out,env=env).stdout.decode().strip()
        p["run"](*cli,"preceding",src,other,env=env)
        other.chmod(0o755)
        observe=lambda app:readings(app,src,address,pkg/"private")
        case=dict(original=observe(src),terminal_status=terminal,preceding=observe(other))
        assert case["original"]["subscribed_byte"]==case["preceding"]["subscribed_byte"]==0
        assert case["preceding"]["active_tag"]==case["original"]["original_tag"]
        assert case["preceding"]["debugger"]["same_word"] and "path=0/1 flags=0/2048" in case["preceding"]["guest"]
        if delta==0:
            assert terminal.startswith("path refused:") and not mid.exists() and not out.exists(),terminal
        else:
            assert terminal=="published; flagWords agrees: false"
            out.chmod(0o755)
            kept=case["terminal"]=observe(out)
            assert kept["subscribed_byte"]==0 and kept["old_tag_byte"]==29 and kept["active_tag"]==kept["original_tag"]+32
            assert kept["debugger"]["same_word"] and "path=1/1 flags=2048/2048" in kept["guest"]
        results[str(delta)]=case
    a,b=((work/"originals"/f"subscriber-{i}").read_bytes() for i in (0,1))
    assert sum(x!=y for x,y in zip(a,b,strict=True))==1
    return dict(native=c["joint_hash"],cases=results)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("editor",type=Path)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    with TemporaryDirectory(prefix="patchelf-terminal-subscriber-") as tmp:
        result=check(Path(tmp),args.editor.resolve(strict=True))
        args.output.write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
