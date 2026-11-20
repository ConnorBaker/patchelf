"""Read both path origins on the ELF32/i386 paired provider fixtures."""
import argparse
import json
import struct
from pathlib import Path


def origins(path, include_modes=False):
    data = path.read_bytes()
    ident, file_type, machine, _, _, phoff, shoff, _, _, phsize, phnum, shsize, shnum, _ = struct.unpack_from(
        "<16sHHIIIIIHHHHHH", data)
    assert ident[:6] == b"\x7fELF\x01\x01" and machine == 3 and file_type in (2, 3)
    programs = [struct.unpack_from("<8I", data, phoff + i * phsize) for i in range(phnum)]
    sections = [struct.unpack_from("<10I", data, shoff + i * shsize) for i in range(shnum)]

    def from_image(address):
        # The elected origins in these fixtures are initialized file pages.
        found = None
        for kind, offset, va, _, file_size, mem_size, _, _ in programs:
            if kind == 1 and va // 4096 <= address // 4096 < (va + mem_size + 4095) // 4096:
                assert file_size and offset % 4096 == va % 4096
                assert mem_size == file_size or address < va + file_size
                found = offset + address - va
        assert found is not None and 0 <= found < len(data)
        return found

    def tags(get_byte, size):
        result = {}
        for pos in range(0, size - 7, 8):
            raw = bytes(get_byte(pos + j) for j in range(8))
            tag, value = struct.unpack("<II", raw)
            if tag == 0:
                return result
            result.setdefault(tag, []).append(value)
        raise ValueError("missing DT_NULL")

    dynamic, = [s for s in sections if s[1] == 6]
    pool = sections[dynamic[6]]
    assert pool[1] == 3
    section_rows = tags(lambda i: data[dynamic[4] + i], dynamic[5])
    def search_path(rows):
        path, = [(tag, index) for tag in (15, 29) for index in rows.get(tag, [])]
        return path

    section_mode, path_index = search_path(section_rows)
    section_at = pool[4] + path_index
    segment, = [h for h in programs if h[0] == 2]
    rows = tags(lambda i: data[from_image(segment[2] + i)], segment[4])
    pool_va, = rows[5]
    runtime_mode, path_index = search_path(rows)
    width, = rows[10]
    indices = []
    for i in range(path_index, width):
        pos = from_image(pool_va + i)
        indices.append(pos)
        if data[pos] == 0:
            break
    assert indices and data[indices[-1]] == 0
    end = data.index(0, section_at, pool[4] + pool[5])
    result = dict(section_offset=section_at, section_text=data[section_at:end].decode("ascii"),
                runtime_offsets=indices, runtime_text=bytes(data[i] for i in indices[:-1]).decode("ascii"))
    if include_modes:
        result.update(section_mode=section_mode, runtime_mode=runtime_mode)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    print(json.dumps({p.name: origins(p) for p in parser.parse_args().files}, indent=2))
