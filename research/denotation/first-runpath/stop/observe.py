"""Test a candidate terminating cell in three installations of the same original ELF."""
import hashlib
import json
import re
import runpy
import struct
import subprocess
import tempfile
from pathlib import Path

research = Path(__file__).resolve().parents[3]
reader = runpy.run_path(str(research / "compact-editor/active-table-source/lld-first/readers/replay.py"))
env = reader["FIXED"]
expected = "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"


def read_cell(exe, address, provider):
    args = ["gdb", "-nx", "-batch"]
    if provider:
        args.extend(["-ex", f"set environment LD_PRELOAD {provider}"])
    args.extend(["-ex", "start", "-ex",
                 f'printf "cell-is-zero %d %d\\n", *(unsigned long*){address} == 0, *(unsigned long*){address+8} == 0',
                 "-ex", "continue", "--args", exe])
    reply = subprocess.run(args, capture_output=True, text=True, env=env, check=True)
    assert "exited normally" in reply.stdout and "42" in reply.stdout, reply
    match = re.search(r"^cell-is-zero ([01]) ([01])$", reply.stdout, re.M)
    assert match, reply.stdout
    return [x == "1" for x in match.groups()]


def observe(work):
    reader["sources"](work)
    exe = work / "vexe-lld"
    data = exe.read_bytes()
    _, _, phdrs, _ = reader["directory"](data)
    dynamic, = [row for _, row in phdrs if row[0] == 2]
    address = dynamic[3] + dynamic[5]
    assert hashlib.sha256(data).hexdigest() == expected
    assert struct.unpack_from("<QQ", data, dynamic[2] + dynamic[5]) == (0, 0)
    relocs = subprocess.check_output(["readelf", "-rW", exe], text=True, env=env)
    result = {"default": read_cell(exe, address, None)}
    for i, name in enumerate(["__gmon_start__", "_ITM_deregisterTMCloneTable"]):
        assert re.search(fr"^{address+i*8:016x}\s+.* R_AARCH64_GLOB_DAT\s+\S+ {name} \+", relocs, re.M)
        library = work / (name + ".so")
        subprocess.run(["cc", "-Wall", "-Werror", "-shared", "-fPIC", "-xc", "-", "-o", library],
                       input=f"void {name}(void) {{}}\n", text=True, env=env, check=True)
        result[name] = read_cell(exe, address, library)
    assert list(result.values()) == [[True, True], [False, True], [True, False]], result
    return {"source": expected, "address": hex(address), "at_main_zero_tag_and_operand": result}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-stop-") as tmp:
        print(json.dumps(observe(Path(tmp)), indent=2))
