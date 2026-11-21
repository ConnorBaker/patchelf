"""Run unchanged Nix Bash with both genuine loaders and isolate kernel PT_INTERP selection."""
import argparse
import errno
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASH = Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash")
BASH_DIGEST = "7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
EDITOR_DIGEST = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
SHELL = 'printf "%s %s\\n" "$BASH_VERSION" "$((29 + 13))"; while IFS= read -r line; do case "$line" in *"ld-linux-aarch64.so.1") printf "%s\\n" "${line##* }"; break;; esac; done < /proc/self/maps'
EXPECTED = "5.3.20(1)-release 42"
ENV = {"LC_ALL": "C", "PATH": os.defpath}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def interpreter(data):
    assert data[:6] == b"\x7fELF\x02\x01"
    base, = struct.unpack_from("<Q", data, 32)
    step, count = struct.unpack_from("<HH", data, 54)
    only, = [base + step * i for i in range(count)
             if struct.unpack_from("<I", data, base + step * i)[0] == 3]
    offset, = struct.unpack_from("<Q", data, only + 8)
    size, = struct.unpack_from("<Q", data, only + 32)
    raw = data[offset:offset+size]
    assert raw.endswith(b"\0")
    return offset, size, os.fsdecode(raw.split(b"\0", 1)[0])


def without_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def exercise(editor, d):
    suite = json.loads(gzip.decompress((HERE.parent / "product-suite" / "corpus.json.gz").read_bytes()))
    row, = (r for r in suite["files"] if r["kind"] == "loader" and r["system"] == "nix")
    assert row["old_tag"] is None and row["family"] == "absent" and row["commands"]["upstream"]["exit"] == 0
    original = Path(row["path"])
    assert sha(original) == row["sha"] and sha(BASH) == BASH_DIGEST and sha(editor) == EDITOR_DIGEST
    assert suite["request"] == "$ORIGIN/../lib"
    product = d / "new" / original.name
    matching = d / "old" / original.name
    selected = d / "current" / original.name
    for p in [product, matching, selected]:
        p.parent.mkdir()
    shutil.copy2(original, matching)
    output = subprocess.run([editor, "--force-rpath", "--set-rpath", suite["request"], "--output", product, original],
                            check=True, capture_output=True, env=ENV)
    assert not output.stdout and not output.stderr and sha(product) == row["commands"]["upstream"]["sha"]
    assert sha(matching) == row["sha"] and sha(original) == row["sha"]
    def tags(p):
        out = subprocess.check_output(["readelf", "-Wd", p], text=True, env=ENV)
        return {"needed": re.findall(r"\(NEEDED\).*?\[(.*?)\]", out),
                "paths": re.findall(r"\((RUNPATH|RPATH)\).*?\[(.*?)\]", out)}
    assert tags(original) == {"needed":[], "paths":[]}
    assert tags(product) == {"needed":[], "paths":[("RPATH",suite["request"])]}
    source = BASH.read_bytes()
    pos, size, interp = interpreter(source)
    assert Path(interp) == original
    fresh = os.fsencode(selected)
    assert len(fresh) < size
    guest = d / "kernel-bash"
    guest.write_bytes(source[:pos] + fresh.ljust(size, b"\0") + source[pos+size:])
    guest.chmod(0o755)
    assert interpreter(guest.read_bytes()) == (pos, size, str(selected))
    for p in (BASH,guest):
        assert tags(p) == {"needed":["libdl.so.2","libc.so.6",original.name], "paths":[("RUNPATH",str(original.parent))]}
    # A one-name change in a separate control guest isolates a missing DSO;
    # BASH itself is always immutable and used unchanged in the explicit loader tests.
    old = b"libdl.so.2\0"
    missing_name = b"q0nix.so.9\0"
    assert len(old) == len(missing_name) and source.count(old) == 1
    missing = d / "missing-dso"
    missing.write_bytes(source.replace(old, missing_name))
    missing.chmod(0o755)
    assert tags(missing)["needed"][0] == missing_name[:-1].decode()
    cases = []
    def run(label, base, expect, loader=None, named_library=None):
        argv = [*base,"--noprofile","--norc","-c",SHELL]
        def normalized(s):
            return s.replace(str(d), "<trial>")
        try:
            proc = subprocess.run(argv, cwd="/", env=ENV, preexec_fn=without_core,
                                  capture_output=True, text=True, timeout=10)
        except OSError as e:
            assert expect == "ENOENT" and e.errno == errno.ENOENT
            status = "ENOENT"
            stdout = stderr = ""
        else:
            stdout, stderr = proc.stdout, proc.stderr
            if expect == 0:
                assert proc.returncode == 0 and not stderr, (label,proc)
                assert stdout.splitlines() == [EXPECTED,str(loader)], (label,stdout)
            elif expect == 127:
                assert proc.returncode == 127 and not stdout
                assert named_library + ": cannot open shared object file" in stderr, stderr
            else:
                assert expect == -signal.SIGSEGV and proc.returncode == expect and not stdout, (label,proc)
            status = proc.returncode
        cases.append({"case":label, "argv":[normalized(os.fspath(a)) for a in argv], "status":status,
                      "stdout":normalized(stdout), "stderr":normalized(stderr)})
    run("installed guest, kernel reads installed PT_INTERP", [BASH], 0, loader=original)
    for lp in (False,True):
        opt = ["--library-path",original.parent] if lp else []
        suffix = ", explicit Nix glibc directory" if lp else ", original guest RUNPATH"
        run("unchanged Bash, invoke original loader" + suffix, [matching,*opt,BASH], 0, loader=matching)
        run("unchanged Bash, invoke upstream-edited loader" + suffix, [product,*opt,BASH], -signal.SIGSEGV)
    run("missing DSO with original loader", [matching,"--library-path",original.parent,missing], 127,
        named_library=missing_name[:-1].decode())
    # Switch only the installed interpreter at one absolute name; the single
    # incoming PT_INTERP guest, its dynamic entries and arguments stay fixed.
    run("retargeted guest with absent PT_INTERP", [guest], "ENOENT")
    for kind,image,expected in [("original",matching,0),("edited",product,-signal.SIGSEGV),("restored",matching,0)]:
        deploy = selected.with_suffix(".deploy")
        shutil.copy2(image,deploy)
        deploy.replace(selected)
        run("kernel PT_INTERP " + kind,[guest],expected,loader=selected)
    assert sha(original)==row["sha"] and sha(BASH)==BASH_DIGEST
    return {"editor":sha(editor),"upstream_source":"2b4b49d36b62690860414dd127f567be4f1f3208",
            "request":suite["request"], "original_loader":str(original),"original_loader_sha":sha(original),
            "upstream_output_sha":sha(product), "bash":str(BASH),"bash_sha":sha(BASH),
            "guest_pt_interp_extent":[pos,size],"kernel_guest_change":"replace only PT_INTERP pathname and pad remaining extent with NUL",
            "missing_dso_guest_sha":sha(missing),"old_path_roles":tags(original),"new_path_roles":tags(product),
            "environment":ENV, "kernel":os.uname().release, "cases":cases}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--upstream",required=True,type=Path)
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    # Keep the temporary interpreter filename within the original PT_INTERP extent.
    with tempfile.TemporaryDirectory(prefix="ld-guest-",dir="/tmp") as tmp:
        result=exercise(a.upstream.resolve(),Path(tmp))
    if a.report:
        a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(result['cases'])} outcomes distinguish original, edited, missing provider and missing interpreter")
