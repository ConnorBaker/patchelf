"""Link ordinary DSOs with two ELF descriptions of the same shutdown callbacks."""
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

source = """#include <unistd.h>
void legacy(void) { write(1, "L", 1); }
__attribute__((destructor(202))) static void middle(void) { write(1, "M", 1); }
__attribute__((destructor(303))) static void last(void) { write(1, "H", 1); }
void run(void) { write(1, "B", 1); }
"""


def link(work, name, attribute, flags):
    into = work / name
    into.mkdir()
    c = into / "library.c"
    c.write_text(source.replace("void legacy", attribute + "void legacy"))
    lib = into / "liborder.so"
    subprocess.run(["cc", "-Werror", "-fPIC", "-shared", "-nostartfiles", c,
                    "-Wl,-soname,liborder.so", *flags, "-o", lib], check=True)
    dynamic = subprocess.check_output(["readelf", "-dW", lib], text=True)
    nbytes = int(re.search(r"\(FINI_ARRAYSZ\)\s+(\d+)", dynamic)[1])
    names = re.findall(r"^\s*0x[0-9a-fA-F]+\s+\(([^)]+)\)", dynamic, re.M)
    assert names[-1] == "NULL"
    return {"legacy_tag": "FINI" in names, "array_bytes": nbytes, "tags": names}


def observe(work):
    cases = {"legacy": ("", ["-Wl,-fini,legacy"]), "array": ("__attribute__((destructor(101))) ", []),
             "wrong_order": ("__attribute__((destructor(404))) ", [])}
    results = {name: link(work, name, attr, flags) for name,(attr,flags) in cases.items()}
    main = work / "main.c"
    main.write_text("void run(void); int main(void) { run(); return 0; }\n")
    exe = work / "consumer"
    subprocess.run(["cc", main, "-L"+str(work/"legacy"), "-lorder", "-Wl,-rpath,$ORIGIN", "-o", exe], check=True)
    for name, observations in results.items():
        path = work / name / "consumer"
        shutil.copy(exe, path)
        env = {k: v for k, v in os.environ.items() if k not in {"LD_PRELOAD","LD_LIBRARY_PATH","LD_AUDIT"}}
        observations["stdout"] = subprocess.check_output([path], env=env, text=True)
    assert [r["stdout"] for r in results.values()] == ["BHML", "BHML", "BLHM"]
    assert [r["legacy_tag"] for r in results.values()] == [True,False,False]
    assert results["array"]["array_bytes"]*2 == results["legacy"]["array_bytes"]*3
    assert sorted(t for t in results["legacy"]["tags"] if t != "FINI") == sorted(results["array"]["tags"])
    for observed in results.values():
        observed["live_tag_count"] = len(observed.pop("tags")) - 1
    return results


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-exit-order-") as tmp:
        print(json.dumps(observe(Path(tmp)), indent=2))
