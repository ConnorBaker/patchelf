"""Check weak relocations on the original, definitions-only and full-map upstream DSOs."""
import ctypes
import os
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "editor/tests"))
from comparison import sections


def weak_slots(file):
    raw = file.read_bytes()
    assert raw[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<H", raw, 18)[0] == 183
    _, _, directory = sections(raw)
    (syms,) = (i for i, row in enumerate(directory) if row[1] == 11)
    symbols = directory[syms]
    names = directory[symbols[6]]
    pool = raw[names[4]:names[4] + names[5]]
    slots = {}
    for section in directory:
        if section[1] != 4 or section[6] != syms:
            continue
        for at in range(section[4], section[4] + section[5], section[9]):
            address, info, addend = struct.unpack_from("<QQq", raw, at)
            if info % 2**32 != 1025:  # R_AARCH64_GLOB_DAT
                continue
            offset = symbols[4] + symbols[9] * (info >> 32)
            index, flags, _, owner = struct.unpack_from("<IBBH", raw, offset)
            assert flags >> 4 == 2 and owner == addend == 0
            slots[address] = index, pool[index:pool.index(0, index)]
    return slots


def loaded_answer(file, address):
    process = ctypes.CDLL(None)
    library = ctypes.CDLL(str(file), mode=os.RTLD_NOW | os.RTLD_LOCAL)
    link_map = ctypes.c_void_p()
    process.dlinfo.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_void_p)]
    assert process.dlinfo(library._handle, 2, ctypes.byref(link_map)) == 0  # RTLD_DI_LINKMAP
    bias = ctypes.c_size_t.from_address(link_map.value).value
    target = ctypes.c_void_p.from_address(bias + address).value
    if target is None:
        return "null"
    return "libc" if target == ctypes.cast(process.__cxa_finalize, ctypes.c_void_p).value else "other"


def main(files):
    original, defined, full = map(weak_slots, files)
    assert original.keys() == defined.keys() == full.keys()
    assert sorted(index for index, _ in original.values()) == [1, 16, 44, 70]
    # Demand the new spellings at the four original numeric indices simultaneously.
    for observed, suffix in [(defined, b""), (full, b"_special_suffix")]:
        bytes_at = {}
        for address, (index, old) in original.items():
            new = observed[address][1]
            assert new == old + suffix
            for pos, byte in enumerate(new + b"\0", index):
                bytes_at.setdefault(pos, set()).add(byte)
        conflicts = {pos: values for pos, values in bytes_at.items() if len(values) > 1}
        if suffix:
            assert min(conflicts) == 16 and conflicts[16] == {ord("_"), ord("s")}
        else:
            assert not conflicts

    (watched,) = (address for address, (_, name) in original.items() if name == b"__cxa_finalize")
    env = {key: value for key, value in os.environ.items() if not key.startswith("LD_")}
    for file, expected in zip(files, ["libc", "libc", "null"]):
        answer = subprocess.check_output([sys.executable, "-B", __file__, "--read", file, str(watched)],
                                         env=env, text=True).strip()
        assert answer == expected, (file, answer)
        print(f"{file.name} GLOB_DAT {watched:#x} = {answer}")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--read"]:
        print(loaded_answer(Path(sys.argv[2]).resolve(), int(sys.argv[3])))
    else:
        main([Path(name).resolve() for name in sys.argv[1:]])
