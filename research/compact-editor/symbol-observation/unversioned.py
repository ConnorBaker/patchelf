"""Exercise the two named public symbol families on an ordinary unversioned GNU DSO."""

import hashlib, json, os, subprocess, sys
from pathlib import Path

work = Path(sys.argv[1]).resolve()
tools = [Path(x).resolve() for x in sys.argv[2:]]
work.mkdir()
os.chdir(work)


def run(args, check=True, **kw):
    return subprocess.run(args, text=True, capture_output=True, check=check, **kw)


run(
    [
        "cc",
        "-shared",
        "-fPIC",
        "-nostdlib",
        "-fuse-ld=bfd",
        "-Wl,--hash-style=gnu",
        "-x",
        "c",
        "-",
        "-o",
        "original.so",
    ],
    input="int unversioned_answer(void){return 37;}\n",
)
run(
    ["cc", "-x", "c", "-", "-ldl", "-o", "load"],
    input=r"""
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv) {
 if(argc!=3)return 2;
 void *h=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
 if(!h) return 3;
 int (*f)(void)=dlsym(h,argv[2]); if(!f)return 4;
 printf("%d\n",f());return 0;
}
""",
)
sections = run(["readelf", "-SW", "original.so"]).stdout
assert ".gnu.hash" in sections and ".gnu.version" not in sections
assert run(["./load", "./original.so", "unversioned_answer"]).stdout == "37\n"
mapping = Path("map")
mapping.write_text("unversioned_answer bundled_answer\n")
dest = Path("out.so")
result = {}
for tool in tools:
    dest.write_bytes(b"sentinel")
    os.utime(dest, ns=(123456789, 123456789))
    clear = run(
        [
            tool,
            "--clear-symbol-version",
            "unversioned_answer",
            "--output",
            dest,
            "original.so",
        ],
        False,
    )
    assert (
        clear.returncode
        and dest.read_bytes() == b"sentinel"
        and dest.stat().st_mtime_ns == 123456789
    )
    edit = run(
        [tool, "--rename-dynamic-symbols", mapping, "--output", dest, "original.so"]
    )
    assert run(["./load", "./out.so", "bundled_answer"]).stdout == "37\n"
    assert run(["./load", "./out.so", "unversioned_answer"], False).returncode == 4
    result[hashlib.sha256(tool.read_bytes()).hexdigest()] = dict(
        clear=clear.stderr.strip(),
        renamed_sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),
        new_value=37,
        old_lookup_rc=4,
    )
print(
    json.dumps(
        dict(
            source=hashlib.sha256(Path("original.so").read_bytes()).hexdigest(),
            tools=result,
        )
    )
)
