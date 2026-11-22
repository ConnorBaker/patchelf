"""Check coordinate election, diagnostic precedence and footprint order on a GNU package."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
COMMON = runpy.run_path(str(HERE.parents[1] / "missing-spelling.py"))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean", type=Path)
    p.add_argument("old_path", help="Original product LEAN_PATH")
    p.add_argument("new_path", help="Split product LEAN_PATH")
    args = p.parse_args()
    repo = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    with TemporaryDirectory(prefix="patchelf-string-election-") as temp:
        work = Path(temp)
        COMMON["fixtures"](repo, work)
        original = (work/"strict").read_bytes()
        _,rows,labels = COMMON["CACHE"]["sections"](original)
        shoff, = struct.unpack_from("<Q", original, 40)
        dyn = labels.index(b".dynamic")
        ver = labels.index(b".gnu.version_r")
        dep = rows[dyn][4]
        versions = rows[ver][4]
        def change(*assignments):
            data=bytearray(original)
            for offset, fmt, value in assignments:
                struct.pack_into(fmt, data, offset, value)
            return data
        cases = {"original": original, "empty": b"", "short": original[:55], "truncated_table": original[:0x1000],
                 "bad_link": change((shoff+64*dyn+40, "<I", 300)),
                 "bad_version_link": change((shoff+64*ver+40,"<I", 300)),
                 "bad_version_count": change((shoff+64*ver+44,"<I", 10)),
                 "first_needed_oob": change((dep+8,"<Q", 100000)),
                 "bad_terminator": change((versions+12,"<I",9)),
                 "bad_auxiliary": change((versions+8,"<I",5)),
                 "invalid_link_and_version": change((shoff+64*dyn+40,"<I",300),(versions+12,"<I",9)),
                 "invalid_needed_and_version": change((dep+8,"<Q",100000),(versions+8,"<I",5))}
        files = []
        for name, data in cases.items():
            f=work/("control-"+name)
            f.write_bytes(data)
            files.append(f)
        def run(products):
            res=subprocess.run([args.lean,"-DwarningAsError=true","--run",HERE/"Trace.lean",*files],
                env=dict(os.environ,LEAN_PATH=products),capture_output=True,text=True)
            if res.returncode:
                raise RuntimeError(res.stderr+res.stdout)
            return list(map(json.loads,res.stdout.splitlines()))
        before,after=run(args.old_path),run(args.new_path)
        assert len(before)==len(after)==len(cases)
        for (name,data),a,b in zip(cases.items(),before,after,strict=True):
            ta,tb=a.pop("trace",None),b.pop("trace",None)
            assert a==b,(name,a,b)
            print(name,hashlib.sha256(data).hexdigest(),end=" ")
            if ta is None:
                assert tb is None
                print(a["error"])
            else:
                assert Counter(map(tuple,ta))==Counter(map(tuple,tb))
                print(len(ta),"reads",sum(x!=y for x,y in zip(ta,tb,strict=True)),"changed trace positions",
                      "decoded",[(x["version"],x["read"].split()[0]) for x in a["sites"]])


if __name__=="__main__":
    main()
