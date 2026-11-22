"""Replay the named-cache controls on a normal editor or the Lean command-line parser."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = '1392e3b13cc1d05fcb41642f1e17659d2953ad84'
NAME = b'.note.nixos.ldcache'
HASH = b'0123456789abcdfghijklmnpqrsvwxyz'
STORE = HASH + b'-old'
DESC = b'libunused.so\0=/nix/store/' + STORE + b'/lib/libunused.so\0'
RECORD = struct.pack('<III', 6, len(DESC), 0x63a86cb6) + b'NixOS\0\0\0' + DESC + b'\0' * (-len(DESC) % 4)
ROW = struct.Struct('<IIQQQQIIQQ')
REQUEST = '$ORIGIN/../lib/long-directory-name'


def table(data):
    start, = struct.unpack_from('<Q', data, 40)
    width, count, names = struct.unpack_from('<HHH', data, 58)
    assert width == ROW.size
    rows = [list(ROW.unpack_from(data, start+i*width)) for i in range(count)]
    pos, size = rows[names][4:6]
    return rows, data[pos:pos+size], names


def named(original, independent, early, name):
    data = bytearray(original)
    rows, names, name_id = table(original)
    note_id = len(rows)

    def append(payload, align=1):
        data.extend(b'\0' * (-len(data) % align))
        offset = len(data)
        data.extend(payload)
        return offset

    sections = [(name, 7, RECORD, 4)]
    if independent:
        sections.append((b'.pkg.reference', 1, b'live=' + STORE + b'\0', 1))
    for label, kind, value, align in sections:
        pos = append(value, align)
        rows.append([len(names), kind, 0, 0, pos, len(value), 0, 0, align, 0])
        names += label + b'\0'
    rows[name_id][4:6] = [append(names), len(names)]
    if early:
        # Insert before DYNSYM. Transport real section links and ordinary symbol owners.
        order = [*range(3), note_id, *range(3, note_id), *range(note_id+1, len(rows))]
        moved = {old:new for new,old in enumerate(order)}
        for row in rows:
            row[6] = moved[row[6]]
            if row[1] in (2, 11):
                for at in range(row[4], row[4]+row[5], row[9]):
                    owner, = struct.unpack_from('<H', data, at+6)
                    if owner in moved:
                        struct.pack_into('<H', data, at+6, moved[owner])
        struct.pack_into('<H', data, 62, moved[name_id])
        rows = [rows[old] for old in order]
    shoff = append(b''.join(ROW.pack(*row) for row in rows), 8)
    struct.pack_into('<Q', data, 40, shoff)
    struct.pack_into('<H', data, 60, len(rows))
    return bytes(data)


def build_input(repo, work, profile):
    for name in ['probe.s', 'dynamic.ld', 'grow.py']:
        path = 'lean/tests/fixtures/page-tail/' + name
        (work/name).write_bytes(subprocess.check_output(['git','-C',repo,'show',SOURCE+':'+path]))
    if profile in ['compact', 'overlap']:
        asm = (work/'probe.s').read_text().replace('.global _start', '.global _start\n.hidden _start')
        if profile == 'compact':
            asm += '\n.section .text\n.global octet\n.type octet,%object\noctet: .byte 109\n.size octet,.-octet\n'
        else:
            asm += (HERE/'overlap.s').read_text()
            linker = (work/'dynamic.ld').read_text().replace(' .dynamic :', ' .note.nixos.ldcache : { *(.note.nixos.ldcache) } :image\n .dynamic :')
            (work/'dynamic.ld').write_text(linker)
        (work/'probe.s').write_text(asm)
    spec = importlib.util.spec_from_file_location('page_tail', work/'grow.py')
    fixture = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixture)
    contents, _ = fixture.build(work)
    return contents


def run(argv):
    p = subprocess.run(list(map(os.fsdecode,argv)), capture_output=True, timeout=45)
    return p.returncode, p.stdout.decode(errors='replace').strip(), p.stderr.decode(errors='replace').strip()


def observe(path, scanner, validator):
    data = path.read_bytes()
    rows, names, _ = table(data)
    sections = {names[r[0]:].split(b'\0')[0]:data[r[4]:r[4]+r[5]] for r in rows}
    phoff, = struct.unpack_from('<Q', data, 32)
    size, count = struct.unpack_from('<HH', data, 54)
    types = [struct.unpack_from('<I', data, phoff+i*size)[0] for i in range(count)]
    expression = ('import sys,ctypes; x=ctypes.CDLL(sys.argv[1]); '
                  'print(ctypes.c_ubyte.in_dll(x,sys.argv[2]).value)')
    def symbol(name):
        code, value, _ = run([sys.executable, '-IS', '-c', expression, path, name])
        return int(value) if code == 0 else None
    rc, found, error = run([scanner, path, STORE])
    assert rc == 0 and not error
    return dict(sha256=hashlib.sha256(data).hexdigest(), bytes=len(data),
                named=NAME in sections, mixedCase=b'.note.nixos.ldCache' in sections,
                ptNotes=types.count(4), descriptors=data.count(RECORD),
                independent=sections.get(b'.pkg.reference',b'').decode(),
                hashCount=data.count(HASH), nixReferences=found.splitlines(),
                oldPath=data.count(b'/original/long'), upperX=data.count(b'X'*14),
                lowerX=data.count(b'x'*14), validator=run([validator,'validate',path])[0],
                path=re.findall(r'\((RPATH|RUNPATH)\).*?\[(.*?)\]',run(['readelf','-Wd',path])[1]),
                exec=run([path])[0], dlopen=symbol('sampled'), octet=symbol('octet'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ['repo','editor','scanner','validator','report']:
        parser.add_argument('--'+flag, type=Path, required=True)
    parser.add_argument('--lean', action='store_true', help='editor is pinned lean with the actual product on LEAN_PATH')
    parser.add_argument('--profiles', nargs='+', choices=['late','early','compact','control','overlap'],
                        default=['late','early','compact','control','overlap'])
    args = parser.parse_args()
    records = []
    with tempfile.TemporaryDirectory(prefix='patchelf-case77-named-') as temp:
        for profile in args.profiles:
            work = Path(temp)/profile
            work.mkdir()
            base = build_input(args.repo,work,profile)
            for alias in ([False] if profile=='overlap' else [False,True]):
                src = work/('live' if alias else 'dead')
                dest = src.with_suffix('.out')
                initial = base if profile=='overlap' else named(base,alias,profile in ['early','compact'],
                                                               b'.note.nixos.ldCache' if profile=='control' else NAME)
                src.write_bytes(initial)
                src.chmod(0o755)
                before = observe(src,args.scanner,args.validator)
                assert before['ptNotes']==0 and (before['exec'],before['dlopen'])==(53,0)
                assert bool(before['nixReferences']) and before['validator']==0
                argv = ['--force-rpath','--set-rpath',REQUEST,'--output',dest,src]
                cmd = [args.editor,'--run',HERE/'MainOnly.lean',*argv] if args.lean else [args.editor,*argv]
                code,stdout,stderr = run(cmd)
                assert src.read_bytes()==initial
                after = observe(dest,args.scanner,args.validator) if dest.exists() else None
                preserved = None
                if code != 0:
                    dest.write_bytes(b'existing destination');dest.chmod(0o640)
                    repeated = run(cmd)
                    preserved = (repeated[0]!=0 and dest.read_bytes()==b'existing destination'
                                 and dest.stat().st_mode & 0o777 == 0o640)
                records.append(dict(profile=profile, independent=alias, before=before, status=code,
                                    stdout=stdout,stderr=stderr,after=after,preservedExistingOnError=preserved))
    args.report.write_text(json.dumps(records,indent=2)+'\n')


if __name__ == '__main__':
    main()
