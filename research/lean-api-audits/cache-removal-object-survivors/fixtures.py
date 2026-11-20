"""Generate section-role interventions for the installed Nix libnixstore control."""
import argparse
from pathlib import Path
import struct

parser = argparse.ArgumentParser()
for arg in ("source", "edited", "damaged", "directory"):
    parser.add_argument(arg, type=Path)
args = parser.parse_args()
args.directory.mkdir(parents=True, exist_ok=True)
header = struct.Struct("<IIQQQQIIQQ")

def entry(data, index):
    table = struct.unpack_from("<Q", data, 40)[0]
    return list(header.unpack_from(data, table + index * header.size))

def put(data, index, row):
    table = struct.unpack_from("<Q", data, 40)[0]
    header.pack_into(data, table + index * header.size, *row)

def save(name, data):
    (args.directory / name).write_bytes(data)

for short, path in (("source", args.source), ("output", args.edited)):
    original = path.read_bytes()
    save("source" if short == "source" else "clean", original)
    data = bytearray(original)
    static = entry(data, 36)
    assert static[1] == 2 and static[9] == 24
    off = static[4]
    symbol = data[off + 285 * 24:off + 286 * 24]
    assert symbol[4] & 15 == 1
    new = static.copy()
    new[4:6] = len(data), 48
    new[7] = 1
    data.extend(data[off:off + 24] + symbol)
    put(data, 31, new)
    save("duplicate-" + short, data)
    if short == "output":
        swapped = data.copy()
        put(swapped, 31, static)
        put(swapped, 36, new)
        save("swapped-output", swapped)
    second = new.copy()
    second[4] = len(data)
    data.extend(data[new[4]:new[4] + new[5]])
    put(data, 32, second)
    save("twins-" + short, data)
    if short == "output":
        put(data, 31, second)
        put(data, 32, new)
        save("twins-swapped", data)
        data = bytearray(original)
        comment = entry(data, 31)
        assert comment[8] == 1
        comment[8] = 2
        put(data, 31, comment)
        save("metadata", data)
    for case, member in ([("group-source", 39)] if short == "source" else
                         [("group-correct", 38), ("group-stale", 39)]):
        data = bytearray(original)
        group = entry(data, 31)
        group[1:] = [17, 0, 0, len(data), 8, 36, 1, 4, 4]
        put(data, 31, group)
        data.extend(struct.pack("<II", 1, member))
        save(case, data)
save("damaged", args.damaged.read_bytes())
for label, path, reference in (("infolink-source", args.source, 39),
                               ("infolink-correct", args.edited, 38),
                               ("infolink-stale", args.edited, 39)):
    data = bytearray(path.read_bytes())
    row = entry(data, 31)
    assert row[1] == 1
    row[2] |= 0x40
    row[7] = reference
    put(data, 31, row)
    save(label, data)
