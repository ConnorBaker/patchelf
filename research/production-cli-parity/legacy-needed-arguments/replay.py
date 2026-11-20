"""Verify legacy Cli determines byte roles across physical argv and response files."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
for key in ("candidate","parent","repo","out","true"):
    p.add_argument("--"+key,type=Path,required=True)
a = p.parse_args()
bins = {k:getattr(a,k).resolve() for k in ("candidate","parent")}
sha = lambda b: hashlib.sha256(b).hexdigest()
test = subprocess.check_output(["git","-C",a.repo,"show","38ed328:lean/tests/test-flag-maps.sh"],text=True)
fixture = test[test.index("for name in alpha beta;"):test.index('"$bin" --replace-needed libalpha.so')]
block = test.split('python3 - "$bin" <<\'PY\'\n')[1].split("\nPY\n")[0]
defs = [n for n in ast.parse(block).body if isinstance(n,ast.FunctionDef) and n.name in ("sections","observe")]
ns = {"os":os,"struct":struct}
exec(compile(ast.Module(defs,[]),"shipped-elf-inspector","exec"),ns)
env = {k:os.environ[k] for k in ("PATH","CC","LANG","LC_ALL") if k in os.environ}
h = lambda x: os.fsencode(x).hex()
obs = lambda b: [[h(n) for n in ns["observe"](b)[i]] for i in range(4)]
bad, second, genuine = b"\xffkey", b"\xfekey", "�key".encode()
records = {}
with TemporaryDirectory(prefix="legacy dependency ") as td:
    d = Path(td)
    subprocess.run(["sh","-ec",fixture],cwd=d,env=env,check=True)
    body = (d/"both.so").read_bytes()
    for old,new in ((b"libalpha.so",bad),(b"libbeta.so",genuine)):
        assert body.count(old+b'\0')==1
        body = body.replace(old+b'\0', new.ljust(len(old)+1,b'\0'))
    original = obs(body)
    ordinary = [(bad,second)]
    normal = b"out.so"
    all_bytes = bytes(range(1,256))
    cases = [
        ("separate-output", [b"-o",normal,b"--",bad,second,genuine],genuine,normal,ordinary),
        ("equals-output",[b"--output="+normal,b"--",bad,second,genuine],genuine,normal,ordinary),
        ("joined-output",[b"-o"+normal,b"--",bad,second,genuine],genuine,normal,ordinary),
        ("option-value-collision",[bad,b"-o",genuine,second,b"in.so"],b"in.so",genuine,ordinary),
        ("distinct-response-files",[b"@response-\xff",second,b"--output",normal,b"in.so"],b"in.so",normal,[(genuine,second)]),
        ("output-as-response",[bad,b"@response",b"--output",normal,b"in.so"],b"in.so",normal,[(bad,b"@literal")]),
        ("all-nonzero-bytes",[bad,all_bytes,b"--output",normal,b"in.so"],b"in.so",normal,[(bad,all_bytes)]),
        ("missing-response",[bad,b"@missing",b"--output",normal,b"in.so"],b"in.so",normal,None),
        ("invalid-response-contents",[bad,b"@contents-\xff",b"--output",normal,b"in.so"],b"in.so",normal,None),
        ("invalid-output-filename",[bad,second,b"-o",b"out-\xff",b"in.so"],b"in.so",b"out-\xff",None),
        ("invalid-input-filename",[bad,second,b"-o",normal,b"in-\xff"],b"in-\xff",normal,None),
    ]
    for label,argv,src_name,dst_name,pairs in cases:
        rec = dict(arguments=[h(x) for x in argv],source=original,source_sha256=sha(body),runs={})
        records[label] = rec
        if pairs:
            m = {h(x):h(y) for x,y in pairs}
            rec["expected"] = [[m.get(n,n) for n in row] for row in original]
        for impl,tool in bins.items():
            w=d/(label+"-"+impl);w.mkdir()
            src=w/os.fsdecode(src_name); dst=w/os.fsdecode(dst_name)
            src.write_bytes(body)
            (w/"response-�").write_bytes(b"wrong")
            (w/os.fsdecode(b"response-\xff")).write_bytes(b"  "+genuine+b"\r\n")
            (w/"response").write_bytes(b" @literal \n")
            (w/os.fsdecode(b"contents-\xff")).write_bytes(b"\xff")
            (w/"contents-�").write_bytes(b"wrong")
            dst.write_bytes(b"sentinel")
            if label=="invalid-output-filename":
                (w/"out-�").write_bytes(b"other destination")
            if label=="invalid-input-filename":
                (w/"in-�").write_bytes(body)
            q=subprocess.run([tool,"replace-needed",*argv],env=env,cwd=w,capture_output=True,timeout=15)
            out=dst.read_bytes()
            r=dict(exit=q.returncode,stderr=q.stderr.hex(),output_sha256=sha(out),sentinel=(out==b"sentinel"))
            rec["runs"][impl]=r
            assert src.read_bytes()==body
            if label=="invalid-output-filename":
                r["other_destination_unchanged"]=(w/"out-�").read_bytes()==b"other destination"
            if not r["sentinel"]:
                r["names"]=obs(out)
            if impl=="candidate":
                if pairs:
                    assert q.returncode==0 and r["names"]==rec["expected"], (label,r)
                else:
                    assert q.returncode!=0 and r["sentinel"] and r.get("other_destination_unchanged",True), (label,r)
    for label, argv in [
        ("help",[b"--help",bad,second,b"in.so"]),
        ("invalid-option",[b"--unknown",bad,second,b"in.so"]),
        ("help-with-missing-response",[b"--help",bad,b"@missing"]),
        ("invalid-option-with-missing-response",[b"--unknown",bad,b"@missing"]),
    ]:
        r=records[label]={"arguments":[h(v) for v in argv],"runs":{}}
        for role,tool in bins.items():
            q=subprocess.run([tool,"replace-needed",*argv],env=env,cwd=d,capture_output=True)
            r["runs"][role]=dict(exit=q.returncode,stdout_sha256=sha(q.stdout),stderr=q.stderr.hex())
        assert r["runs"]["candidate"]==r["runs"]["parent"]
        out=bytes.fromhex(r["runs"]["candidate"]["stderr"])
        if "missing-response" in label: assert b"reading @missing" in out and b"unknown flag" not in out.lower()
        elif label=="help": assert r["runs"]["candidate"]["exit"]==0
        else: assert r["runs"]["candidate"]["exit"]!=0
    body=a.true.read_bytes();old=b"libc.so.6";bad_name=b"\xffibc.so.6"
    assert body.count(old+b'\0')==1
    src=d/"true-source"
    src.write_bytes(body.replace(old+b'\0',bad_name+b'\0'));src.chmod(0o755)
    r=records["true"]={"source_sha256":sha(src.read_bytes()),"runs":{}}
    for role,tool in bins.items():
        o=d/("true-"+role)
        q=subprocess.run([tool,"replace-needed",bad_name,"--output",o,old,src],capture_output=True)
        assert q.returncode==0
        mode=o.stat().st_mode & 0o777
        o.chmod(0o755)
        rr=subprocess.run([o],env=env,capture_output=True)
        r["runs"][role]=dict(exit=rr.returncode,needed=subprocess.check_output([tool,"--print-needed",o]).hex(),
                             output_sha256=sha(o.read_bytes()),mode_before_test_chmod=oct(mode))
        assert (role=="candidate")== (rr.returncode==0)
a.out.write_text(json.dumps({"binaries":{k:sha(v.read_bytes()) for k,v in bins.items()},"cases":records},indent=2)+"\n")
