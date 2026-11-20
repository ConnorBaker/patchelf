"""Compile a generated-name API client and the actual previous proof under each source vocabulary."""
import argparse, os, re, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for n in ("old","new","lake","mathlib"):p.add_argument("--"+n,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent
for tag,parent in (("prior",a.old),("shared",a.new)):
    env=dict(os.environ,LEAN_PATH=str((parent/"imports").resolve()))
    for probe in ("generated","archived"):
        with tempfile.TemporaryDirectory() as tmp:
            f=Path(tmp)/("GeneratedNames.lean" if probe=="generated" else "RelocationFrame.lean")
            f.write_bytes((here/f.name if probe=="generated" else a.old/"source"/f.name).read_bytes())
            r=subprocess.run([a.lake.resolve(),"env","lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-R",tmp,f],cwd=a.mathlib,env=env,capture_output=True,text=True)
            assert (r.returncode==0)==(tag=="prior"),(tag,probe,r.stdout,r.stderr)
            if tag=="shared":
                if probe=="generated":
                    lines={int(x) for x in re.findall(r"GeneratedNames\.lean:(\d+):\d+: error\(",r.stdout+r.stderr)}
                    assert lines=={7,8,9,10,11},lines
                else:assert "No goals to be solved" in r.stdout+r.stderr
            print(tag,probe,r.returncode)
