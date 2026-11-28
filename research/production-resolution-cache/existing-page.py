"""Run the fixed-PHT comparison in a caller-owned empty directory (about 24 MiB).

Build the selected theory executable/library and broader editor first, with their ordinary pinned SDK.
"""
from pathlib import Path
import gzip
import json
import os
import runpy
import shlex
import shutil
import struct
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEORY, EDITOR = ROOT / 'theory', ROOT / 'editor'
SELECTED = THEORY / '.lake/build/bin/patchelf-theory'
BROADER = EDITOR / '.lake/build/bin/patchelf'
H = runpy.run_path(str(HERE / 'common-note.py'))
PH = struct.Struct('<IIQQQQQQ')


def trace(path):
    return shlex.split(json.loads(path.read_text())['log'][0]['message'][3:])


def trial(work, combined=False):
    """Rebuild changed sources over the ordinary library and link the actual selected command."""
    project = work / 'project'
    project.mkdir(exist_ok=True)
    common = gzip.decompress((HERE / 'common-note.patch.gz').read_bytes()).decode()
    parts = {h.splitlines()[0]: '--- a/'+h for h in common.split('--- a/')[1:]}
    files = list(parts) if combined else ['theory/ElfTheory/CacheBuild.lean']
    for name in files:
        (project / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, project / name)
        sp.run(['patch', '-p1'], cwd=project, input=parts[name], text=True, check=True)
    sp.run(['patch', '-p0', '-i', HERE / ('existing-page-union.patch' if combined else 'existing-page.patch')],
           cwd=project if combined else project / 'theory', check=True)
    # List dependencies before their consumers. The existing Lake setup files supply the other exact imports.
    files.sort(key=lambda n: (not n.startswith('editor/'), n.endswith('CacheBuild.lean'),
                               'Header.lean' not in n and 'Removal.lean' not in n, n))
    imports, replacements = {}, {}
    for name in files:
        package, sub = name.split('/', 1)
        build = ROOT / package / '.lake/build'
        dest = (project / name).with_suffix('')
        ir = (build / 'ir' / sub).with_suffix('')
        library = (build / 'lib/lean' / sub).with_suffix('')
        lean = next(word for word in trace(library.with_suffix('.trace')) if word.endswith('/bin/lean'))
        setup = json.loads(ir.with_suffix('.setup.json').read_text())
        setup['importArts'].update(json.loads((THEORY / '.lake/build/ir/ReplacementCmd.setup.json').read_text())['importArts'])
        setup['importArts'].update(imports)
        setupPath = dest.with_suffix('.setup.json')
        setupPath.write_text(json.dumps(setup))
        sp.run([lean, '-DwarningAsError=true', '--setup', setupPath, '-o', dest.with_suffix('.olean'),
                '-c', dest.with_suffix('.c'), project / name], cwd=project / package, check=True)
        imports[setup['name']] = [[str(dest.with_suffix('.olean'))]]
        flags = trace(ir.with_suffix('.c.o.export.trace'))
        sp.run([arg.replace(str(ir), str(dest)) for arg in flags], check=True)
        replacements[str(ir.with_suffix('.c.o.export'))] = str(dest.with_suffix('.c.o.export'))
    # Kernel-check the external equivalence on all bounded occupied offers at the new entry.
    checkSetup = json.loads((THEORY / '.lake/build/ir/ReplacementCmd.setup.json').read_text())
    checkSetup['importArts'].update(imports)
    for proof in ('AttachedBuildOffer', 'RetainedBuildOffer'):
        checkSetup.update(name=proof)
        setupPath = project / 'offer.setup.json'
        setupPath.write_text(json.dumps(checkSetup))
        sp.run([lean, '-DwarningAsError=true', '--setup', setupPath, HERE / (proof+'.lean')], check=True)
    rsp = SELECTED.with_suffix('.rsp').read_text()
    for before, after in replacements.items():
        rsp = rsp.replace(before, after)
    (project / 'link.rsp').write_text(rsp)
    native = project / ('union' if combined else 'trial')
    sp.run([flags[0], '-o', native, '@'+str(project / 'link.rsp')], check=True)
    return native


def previous_vacant(moved):
    """Regenerate the archived dormant input to the rename using the recorded wire templates.
    Check the complete intermediate hash before using it. This avoids a second native build.
    """
    erased = moved / 'erased.so'
    existing = moved / 'given-packet.so'
    assert H['build'](BROADER, erased, existing)
    packet, = H['named'](existing)
    data = bytearray(erased.read_bytes())
    sections = H['PACKAGE']['sections'](data)
    _, row, _, _ = next(s for s in sections if s[0] and s[2][1] == 0)
    labels = next(s[2] for s in sections if s[3] == b'.shstrtab')
    index = data[labels[4]:labels[4]+labels[5]].index(b'.note.nixos.ldcache\0')
    start, = struct.unpack_from('<Q', data, 32)
    count, = struct.unpack_from('<H', data, 56)
    entries = [(i, PH.unpack_from(data, i)) for i in range(start, start+count*PH.size, PH.size)]
    pg, _ = next(e for e in entries if e[1][0] == 0)
    base, load = max((e for e in entries if e[1][0] == 1), key=lambda e: e[1][2]+e[1][5])
    pos = (len(data)+3)//4*4
    va, width = load[3]+pos-load[2], pos+len(packet)-load[2]
    PH.pack_into(data, pg, 4, 4, pos, va, va, len(packet), len(packet), 4)
    struct.pack_into('<QQ', data, base+32, width, width)
    struct.pack_into('<IIQQQQIIQQ', data, row, index, 7, 2, va, pos, len(packet), 0, 0, 4, 0)
    data.extend(bytes(pos-len(data)) + packet)
    out = moved / 'original-vacant-output.so'
    out.write_bytes(data)
    assert H['sha'](out) == '2c25dfc5b508124c71804e505f553e4ea3bc8f60cbcd995855dcedf090eaacdf'
    return out


def main(work):
    work.mkdir(exist_ok=True)
    if any(work.iterdir()):
        raise SystemExit('Use an empty output directory. The replay writes the native and ELF fixtures there.')
    sys.path.insert(0, str(THEORY / 'tests'))
    cpp = runpy.run_path(str(THEORY / 'tests/needed_version.py'))['upstream'](work)
    moved, guest, span, *_ = H['PACKAGE']['prepare'](work, cpp, SELECTED)
    cached = previous_vacant(moved)
    (moved / 'lib/pkgz.so.1').symlink_to('libz.so.1')
    src, broad, out = [moved / (name+'.so') for name in ('renamed', 'broad-built', 'existing')]
    H['run'](cpp, '--replace-needed', 'libz.so.1', 'pkgz.so.1', '--output', src, cached)
    assert H['sha'](src) == '39fa5fdec998217db450f63ae37b9391cc2ffc395d93c10d735213e803162c8d'
    assert H['build'](BROADER, src, broad) and H['sha'](broad) == 'aea53b0c1f7fbd12f546947be37b4443cf93fbdbb515f76ba889c6b57f0fc184'
    edit = trial(work)
    assert H['build'](edit, src, out) and H['sha'](out) == '2d782ddddd2dcb1218bbc3085c4f1aa5752d8825b23388ce52241d33968b1458'
    assert len(guest(out)) == 1 and H['named'](out) == H['nominal'](out) == H['nominal'](broad)
    H['repeat'](out, moved / 'again.so', (SELECTED, BROADER, cpp, edit))
    printed = moved / 'printed.so'
    stdout = H['run'](edit, '--print-rpath', '--print-needed', '--build-resolution-cache', '--output', printed, src)
    assert printed.read_bytes() == out.read_bytes() and stdout == H['run'](SELECTED, '--print-rpath', '--print-needed', src)
    assert [span(f, 512, 1)[0] for f in (src, out, broad)] == [1, 4, 1]
    labels = next(s[1] for s in H['PACKAGE']['sections'](src.read_bytes()) if s[3] == b'.shstrtab')
    for address, expected in [(512, False), (568, True)]:
        data = bytearray(src.read_bytes())
        struct.pack_into('<Q', data, labels+16, address)
        pinned = moved / f'subscribed-{address}.so'
        pinned.write_bytes(data)
        assert H['build'](edit, pinned, printed) == expected
    for name in ('erased', 'labels', 'header'):
        assert not H['build'](edit, moved / (name+'.so'), printed)
    shutil.copyfile(ROOT / 'tests/bar.c', work / 'bar.c')
    H['run']('cc', '-g', '-O2', '-fpic', '-c', 'bar.c', '-o', 'bar.o', cwd=work)
    H['run']('cc', '-g', '-O2', '-Wl,--disable-new-dtags', '-shared', '-L.', '-Wl,-rpath,'+str(work / 'no-such-path'), '-o', 'libbar.so', 'bar.o', cwd=work)
    assert H['build'](edit, work / 'libbar.so', printed) and H['build'](SELECTED, work / 'libbar.so', moved / 'baseline.so')
    assert printed.read_bytes() == (moved / 'baseline.so').read_bytes()
    union = trial(work, combined=True)
    assert H['build'](union, src, printed) and printed.read_bytes() == out.read_bytes()
    for name, saved in [('erased', 'erased'), ('labels', 'label-high'), ('header', 'label-header')]:
        assert H['build'](union, moved / (name+'.so'), printed)
        assert H['sha'](printed) == H['SAVED']['releases']['seven_public_BUILD'][saved]['output']['sha256']
    assert H['build'](union, work / 'libbar.so', printed) and printed.read_bytes() == (moved / 'baseline.so').read_bytes()
    print(f'combined native {H["sha"](union)}')
    print(f'ordinary native {H["sha"](edit)}, source {H["sha"](src)}, same-page output {H["sha"](out)}')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
