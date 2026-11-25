"""Read the last dispatch from each pinned process as well as its elected file words."""
import json
import re
import runpy
import shutil
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parents[1] / "replay.py"))
reader = prior["h"]
pin = json.loads((HERE.parents[1] / "same-file.json").read_text())


def dispatch(path, slot, expected):
    commands = ["set disable-randomization off", "break *0x210820", "break *0x2108b0", "run"]
    sample = f'printf "sample %#lx %#lx %d\\n", $pc, *(unsigned long*){slot}, *(unsigned char*)0x230b40'
    commands.extend([sample, "continue"] * len(expected))
    args = ["gdb", "-nx", "-nh", "-q", "-batch", "-iex", "set debuginfod enabled off"]
    out = subprocess.check_output(args + [x for cmd in commands for x in ("-ex", cmd)] + [path],
                                  text=True, env=reader["FIXED"])
    observed = re.findall(r"^sample (0x[0-9a-f]+) (0x[0-9a-f]+) ([01])$", out, re.M)
    assert observed == [(hex(pc), "0x2108b0", str(done)) for pc,done in expected]
    assert re.search(r"^42\[Inferior .* exited normally\]$", out, re.M)
    return observed


def trace(path, role):
    digest = prior["sha"](path)
    assert digest == pin["cases"][role]["sha256"]
    data = path.read_bytes()
    assert struct.unpack_from("<H", data, 16) == (2,)  # Fixed-base ET_EXEC.
    *_, file = reader["image"](data)
    dyn, = [p for _, p in reader["directory"](data)[2] if p[0] == 2]
    entries = []
    for i, (tag, value) in enumerate(struct.iter_unpack("<QQ", file(dyn[3], dyn[5]))):
        if tag == 0:
            break
        entries.append((tag, dyn[3]+16*i+8, value))
    array, = [value for tag, _, value in entries if tag == 26]
    size, = [value for tag, _, value in entries if tag == 28]
    words = [v for v, in struct.iter_unpack("<Q", file(array, size))]
    legacy = [(addr, value) for tag, addr, value in entries if tag == 13]
    if role == "vexe-lld":
        [(slot, target)] = legacy
        assert (slot, array, words) == (0x220a78, 0x220930, [0x210820])
    else:
        slot, target = array, words[0]
        assert (legacy, slot, words) == ([], 0x220928, [0x2108b0, 0x210820])
    assert target == 0x2108b0
    observed = dispatch(path, slot, [(0x210820, 0), (target, 1)])
    return dict(sha256=digest, array=hex(array), cells=list(map(hex,words)), last_slot=hex(slot),
                last_file_target=hex(target), pc_word_completed=observed)


def size_controls(edited, work):
    data = edited.read_bytes()
    _, shoff, programs, sections = reader["directory"](data)
    names = sections[struct.unpack_from("<H", data, 62)[0]][1]
    strings = data[names[4]:names[4]+names[5]]
    (index, sec), = [(i,s) for i,s in sections if strings[s[0]:].split(b"\0",1)[0] == b".fini_array"]
    assert (sec[1], sec[3], sec[5]) == (15, 0x220928, 16)
    dyn, = [p for _,p in programs if p[0] == 2]
    rows = list(struct.iter_unpack("<QQ", data[dyn[2]:dyn[2]+dyn[5]]))
    stop = next(i for i,(tag,_) in enumerate(rows) if tag == 0)
    row, = [i for i,(tag,value) in enumerate(rows[:stop]) if tag == 28 and value == 16]
    dyn_size, sec_size = dyn[2]+16*row+8, shoff+64*index+32
    out = {}
    for name,field,order in [("dynamic-size",dyn_size,[(0x2108b0,0)]),
                             ("section-size",sec_size,[(0x210820,0),(0x2108b0,1)])]:
        changed = bytearray(data)
        struct.pack_into("<Q",changed,field,8)
        assert [i for i,(a,b) in enumerate(zip(data,changed)) if a != b] == [field]
        physical = struct.unpack_from("<QQ",changed,sec[4])
        assert physical == (0x2108b0,0x210820)
        file = work/name
        file.write_bytes(changed)
        file.chmod(0o755)
        out[name] = dict(sha256=prior["sha"](file), changed_file_offset=hex(field),
                         section_size=struct.unpack_from("<Q",changed,sec_size)[0],
                         dynamic_size=struct.unpack_from("<Q",changed,dyn_size)[0],physical=list(map(hex,physical)),
                         pc_word_completed=dispatch(file,sec[3],order))
    return out


def compare(old, edited):
    records = {role:trace(path,role) for role,path in [("vexe-lld",old),("callback",edited)]}
    with TemporaryDirectory(prefix="patchelf-finalizer-sizes-") as work:
        return records | size_controls(edited, Path(work))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        fixture = runpy.run_path(str(HERE.parents[1] / "same-file.py"))
        joint = fixture["joint"]
        with TemporaryDirectory(prefix="patchelf-shutdown-target-") as scratch:
            w = Path(scratch)
            reader["sources"](w)
            native = joint["package"]["build_pinned"](w,joint["pin"]["source"])
            assert prior["sha"](native) == pin["callback"]
            shutil.copy2(w/"vexe-lld", w/"callback")
            prior["run"](native,"--set-rpath",reader["REQUEST"],w/"callback")
            result = compare(w/"vexe-lld",w/"callback")
    else:
        result = compare(*(Path(x).resolve(strict=True) for x in sys.argv[1:]))
    print(json.dumps(result,indent=2))
