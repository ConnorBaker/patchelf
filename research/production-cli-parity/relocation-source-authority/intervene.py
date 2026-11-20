"""Intervene on the ELF header fields implicated in runtime PLT election."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def layout(data, tag):
    phoff, shoff = struct.unpack_from('<QQ', data, 32)
    phent, phnum, shent, shnum, shstr = struct.unpack_from('<HHHHH', data, 54)
    programs = [struct.unpack_from('<IIQQQQQQ', data, phoff + i * phent) for i in range(phnum)]
    sections = [struct.unpack_from('<IIQQQQIIQQ', data, shoff + i * shent) for i in range(shnum)]
    strings = sections[shstr][4]
    byname = {data[strings + s[0]:].split(b'\0', 1)[0]: s for s in sections}
    dynamic, = [ph for ph in programs if ph[0] == 2]
    pos, = [p + 8 for p in range(dynamic[2], dynamic[2] + dynamic[5], 16)
            if struct.unpack_from('<q', data, p)[0] == tag]
    return pos, strings, byname


def patch_address(file, tag, target):
    data = bytearray(file.read_bytes())
    pos, _, _ = layout(bytes(data), tag)
    struct.pack_into('<Q', data, pos, target)
    file.write_bytes(data)


def run(tool, source, library, role):
    tag, section_name = {'plt': (23, b'.rela.plt'), 'main': (7, b'.rela.dyn')}[role]
    rows = []
    with tempfile.TemporaryDirectory(prefix='plt-election-') as tmp:
        directory = Path(tmp)
        libs = directory / 'lib'
        libs.mkdir()
        shutil.copy2(library, libs / 'libboth.so')
        for hide_section in (False, True):
            original = directory / 'source'
            shutil.copy2(source, original)
            data = original.read_bytes()
            pos, strings, names = layout(data, tag)
            alt = struct.unpack_from('<Q', data, pos)[0]
            sec = names[section_name]
            assert sec[3] != alt
            if hide_section:
                offset = strings + sec[0]
                data = data[:offset] + b'.rela.zzz' + data[offset + 9:]
                original.write_bytes(data)
            middle = directory / 'middle'
            result = subprocess.run([tool, '--set-rpath', '$ORIGIN/lib', '--output', middle, original],
                                    capture_output=True, check=True)
            assert not result.stdout
            removed = directory / 'removed'
            subprocess.run([tool, '--remove-rpath', '--output', removed, middle], check=True)
            for stage, file in [('source', original), ('set', middle), ('remove', removed)]:
                initial = file.read_bytes()
                before = struct.unpack_from('<Q', initial, layout(initial, tag)[0])[0]
                for intervention, address in [('as-written', before), ('source-selected', alt), ('section-selected', sec[3])]:
                    probe = directory / 'probe'
                    shutil.copy2(file, probe)
                    patch_address(probe, tag, address)
                    codes = []
                    for now in (False, True):
                        env = {'LD_LIBRARY_PATH': os.fspath(libs)}
                        if now:
                            env['LD_BIND_NOW'] = '1'
                        codes.append(subprocess.run([probe], env=env, capture_output=True).returncode)
                    assert codes == ([22, 22] if address == alt else [11, 11]), (hide_section, stage, codes)
                    rows.append(dict(hidden=hide_section, stage=stage, intervention=intervention,
                                     pointer=address, original_pointer=before, native=codes, emitted_sha256=sha(initial)))
    return dict(tool=sha(tool.read_bytes()), source=sha(source.read_bytes()), library=sha(library.read_bytes()), rows=rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('tool', 'source', 'library'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--role', choices=('plt', 'main'), default='plt')
    args = parser.parse_args()
    print(json.dumps(run(args.tool.resolve(), args.source.resolve(), args.library.resolve(), args.role), indent=2))
