"""Read or enroll four GLOB_DAT st_name words in the official AArch64 provider."""
import ctypes
import struct
import sys
from pathlib import Path


def fields(data):
    directory, = struct.unpack_from("<Q", data, 40)
    count, = struct.unpack_from("<H", data, 60)
    sections = list(struct.iter_unpack("<II4QII2Q", data[directory:directory + 64 * count]))
    symbols = next(s for s in sections if s[1] == 11)
    ordinal = sections.index(symbols)
    static = next(s for s in sections if s[1] == 2)
    rela = next(s for s in sections if s[1] == 4 and s[6] == ordinal and s[7] == 0)
    entries = struct.iter_unpack("<QQq", data[rela[4]:rela[4] + rela[5]])
    indices = [info >> 32 for _, info, _ in entries if info & 0xffffffff == 1025]
    assert len(indices) == 4
    return ordinal, [symbols[3] + i * 24 for i in indices], static


def register(source, output, high):
    data = bytearray(source.read_bytes())
    section, words, static = fields(data)
    files = [p for p in range(static[4], static[4] + static[5], 24) if data[p + 4] == 4]
    for pos, word in zip(files[:4], words, strict=True):
        struct.pack_into("<BBHQQ", data, pos + 4, 1, 0, section, word + (3 if high else 0), 1 if high else 4)
    output.write_bytes(data)


def read(source):
    _, words, _ = fields(source.read_bytes())
    provider = ctypes.CDLL(str(source.resolve()))
    linkmap = ctypes.c_void_p()
    assert ctypes.CDLL(None).dlinfo(ctypes.c_void_p(provider._handle), 2, ctypes.byref(linkmap)) == 0
    base = ctypes.c_size_t.from_address(linkmap.value).value
    return [ctypes.c_uint32.from_address(base + word).value for word in words]


if __name__ == "__main__":
    action, original, *args = sys.argv[1:]
    if action == "read":
        print(read(Path(original)))
    elif action in ("whole", "high"):
        register(Path(original), Path(args[0]), action == "high")
    else:
        raise SystemExit("expected read FILE, whole FILE OUTPUT, or high FILE OUTPUT")
