"""Try the existing terminal path and general cut operations on the linked zlib package."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
controls=runpy.run_path(str(HERE/"check.py"))
p=controls["p"]
before=json.loads(gzip.decompress((HERE/"results.json.gz").read_bytes()))


def run(work,editor):
    native=editor/".lake/build/bin/patchelf"
    assert p["sha"](native)==before["native"]
    sdk=controls["aligned"]["k"]["d"]["SDK"]
    env=os.environ|{"LEAN_PATH":str(editor/".lake/build/lib/lean"),"PATH":str(sdk)+":"+os.environ["PATH"]}
    originals=controls["prepare"](work,native)
    src=originals["fixed-2"]
    ph,rows=p["support"]["table"](src)
    marked=work/"originals/fixed-2-nonzero-null"
    data=bytearray(src.read_bytes())
    marker=0x1122334455667788
    struct.pack_into("<Q",data,ph[2]+16*(len(rows)-1)+8,marker)
    marked.write_bytes(data)
    marked.chmod(0o555)
    result={}
    for name,source in [("fixed-2",src),("nonzero-null",marked),("fixed-1",originals["fixed-1"])]:
        original=p["sha"](source)
        if name!="nonzero-null": assert original==before["cases"][name]["sha256"]
        lib=work/"package/private"
        libc=p["support"]["libdir"]
        old=p["support"]["table"](source)[1]
        assert old[-1]==(0,marker if name=="nonzero-null" else 0)
        app=work/"package"/name
        mid=work/"package"/(name+"-path")
        cmd=[sdk/"lean","--run",HERE/"terminal.lean",source,mid,app]
        trial=subprocess.run(cmd,env=env,capture_output=True,text=True,check=True)
        assert not trial.stderr
        mid.chmod(0o755)
        middle=p["support"]["table"](mid)[1]
        assert middle[-1]==old[-1] and middle[-2][0]==29
        case=dict(original=original,mid=p["sha"](mid),original_stop=list(old[-1]),original_rows=len(old),
                  status=trial.stdout.strip(),original_process=p["process"](source,[lib]),
                  mid_process=p["process"](mid,[]),mid_readings=controls["readings"](mid))
        result[name]=case
        assert "path=1/1 flags=0/0" in case["mid_process"]
        if name=="fixed-1":
            assert not app.exists() and trial.stdout=="flag refused: no spare DYNAMIC entries\n"
            continue
        assert trial.stdout=="published; flagWords agrees: false\n"
        app.chmod(0o755)
        rows=p["support"]["table"](app)[1]
        assert rows==middle[:-1]+[(0x6ffffffb,2048),old[-1]]
        assert controls["remaining_rows"](source,app)==[[10,[5,4195240],[5,4197644]],[12,[10,244],[10,260]]]
        assert before["cases"]["fixed-2"]["source"]["section"]==controls["readings"](app)["section"]
        needed=p["run"](native,"--print-needed",app).stdout.decode()
        assert needed==p["run"](native,"--print-needed",source).stdout.decode()
        assert p["run"](native,"--print-rpath",app).stdout==b"$ORIGIN/private\n"
        guest=p["process"](app,[libc])
        assert guest=="debug=1/1 same_slot=1 path=1/1 flags=2048/2048 prefix=0/0"
        dbg=controls["debugger"](app,source,lib,libc)
        assert dbg["same_word"] and dbg["original_operand"]==dbg["elected_operand"]==4260328
        assert p["process"](app,[])=={"exit":127,"missing":"libc.so.6"}
        # A moved package can still resolve its ORIGIN-private provider.
        relocated=(work/"package").rename(work/"relocated")
        moved=relocated/name
        assert p["process"](moved,[libc])==guest
        provider=relocated/"private"/p["soname"]
        omitted=provider.rename(work/"absent")
        try:
            assert p["process"](moved,[libc])=={"exit":127,"missing":p["soname"]}
        finally:
            omitted.rename(provider)
            relocated.rename(work/"package")
        output=p["sha"](app)
        p["run"](native,*controls["path"],*controls["flag"],app)
        assert p["sha"](app)==output and p["sha"](source)==original
        case.update(output=output,final_rows=len(rows),last_three=[list(r) for r in rows[-3:]],
                    debugger=dbg,process=guest,needed=needed,repeat=output)
    return {"native":before["native"],"cases":result}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor",type=Path,help="Built 9c24dad4 editor directory")
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-terminal-") as t:
        result=run(Path(t),args.editor.resolve(strict=True))
        args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
