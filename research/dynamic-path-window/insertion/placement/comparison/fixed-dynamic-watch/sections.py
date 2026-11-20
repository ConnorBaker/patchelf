"""Inspect the section non-overlap rule and the static GOT anchor in ELF64LE."""
from pathlib import Path
import struct


def geometry(path):
    data = Path(path).read_bytes()
    table, = struct.unpack_from("<Q", data, 40)
    stride, count, strings = struct.unpack_from("<HHH", data, 58)
    headers = [struct.unpack_from("<IIQQQQIIQQ", data, table + i * stride)
               for i in range(count)]

    def names(section, index):
        start = section[4] + index
        return data[start:data.index(0, start)].decode()

    named = {names(headers[strings], row[0]): row for row in headers}
    spans = sorted((row[4], row[4] + row[5], name) for name, row in named.items()
                   if row[1] != 8 and row[5])
    overlaps = [[name, other, min(stop, end) - next_start]
                for i, (_, stop, name) in enumerate(spans)
                for next_start, end, other in spans[i+1:] if next_start < stop]
    symtab = named[".symtab"]
    anchors = [value for pos in range(symtab[4], symtab[4] + symtab[5], symtab[9])
               for index, value in [struct.unpack_from("<I4xQ", data, pos)]
               if names(headers[symtab[6]], index) == "_GLOBAL_OFFSET_TABLE_"]
    got = named[".got"]
    return {"overlaps": overlaps, "gotFileOffset": got[4], "gotAddress": got[3],
            "gotSize": got[5], "anchors": anchors}
