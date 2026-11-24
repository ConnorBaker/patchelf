"""Apply the maintained duplicate SONAME input to the pinned native resolver replay."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def with_duplicate(image, stale):
    data = bytearray(image.read_bytes())
    table = struct.unpack_from('<Q', data, 40)[0]
    width, count = struct.unpack_from('<HH', data, 58)
    sections = [struct.unpack_from('<II4QII2Q', data, table + i * width) for i in range(count)]
    dyn, = [s for s in sections if s[1] == 6]
    words = list(range(dyn[4], dyn[4] + dyn[5], 16))
    terminal = next(i for i in words if struct.unpack_from('<Q', data, i)[0] == 0)
    soname, = [i for i in words if i < terminal and struct.unpack_from('<Q', data, i)[0] == 14]
    assert terminal + 32 <= dyn[4] + dyn[5] and data[terminal:terminal+32] == bytes(32)
    data[terminal:terminal+16] = data[soname:soname+16]
    if stale:
        struct.pack_into('<Q', data, soname + 8, sections[dyn[6]][5])
    return data


def check(work, baseline, selected, first, final):
    modulepath = Path(__file__).resolve().parents[4] / 'denotation/cache/proposed-native-loader/replay.py'
    spec = importlib.util.spec_from_file_location('consumer_fixture', modulepath)
    fixture = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixture)
    report = json.loads((baseline / 'report.json').read_text())
    exact, = [r for r in report["results"] if r["case"] == "exact-lean-proposed-normal"]
    cache_event = "trying cached file=" + exact["selected"]["provider"]
    results = []
    for mode, stale in [('exact', False), ('exact', True), ('hint', True)]:
        key = mode + ('-stale' if stale else '-valid')
        folder = work / key
        folder.mkdir()
        source = folder / 'librequest.so'
        source.write_bytes(with_duplicate(baseline / mode / source.name, stale))
        app = shutil.copy2(baseline / mode / 'app', folder / 'app')
        original, = [i for i in report['images'] if i['mode'] == mode and i['writer'] == 'no-note']
        expected, = [i for i in report['images'] if i['mode'] == mode and i['writer'] == 'lean']
        assert fixture.note_from_file(source) == []
        images = [('no-note', app)]
        edits = []
        for label, editor in [('selected', selected), ('first', first), ('final', final)]:
            destination = folder / label
            destination.mkdir()
            lib = destination / source.name
            for combined in [True, False]:
                lib.write_bytes(b'sentinel')
                call = [editor] + (['--print-soname'] if combined else []) + [
                    '--build-resolution-cache', '--output', lib, source]
                proc = subprocess.run(call, capture_output=True)
                should_pass = not stale or (not combined and label != 'selected')
                if should_pass:
                    assert proc.returncode == 0 and proc.stdout == (b'librequest.so\n' if combined else b''), (call, proc)
                    descriptor, = fixture.note_from_file(lib)
                    assert descriptor.hex() == expected['note_hex']
                else:
                    assert proc.returncode == 1 and proc.stdout == b'' and lib.read_bytes() == b'sentinel', (call, proc)
                edits.append(dict(editor=label, combined=combined, returncode=proc.returncode, sha256=sha(lib),
                                  stdout=proc.stdout.decode(), stderr=proc.stderr.decode()))
            if proc.returncode == 0:
                images.append((label, shutil.copy2(app, destination / 'app')))
        row = dict(mode=key, source_file=sha(source), same_origin_requester=original['input_sha256'],
                   emitted_note=expected['note_hex'], producers=edits, runs=[])
        for writer, actual_app in images:
            for loader in ('proposed', 'stock'):
                for override in ('normal', 'override'):
                    note = 'no-note' if writer == 'no-note' else 'lean'
                    old, = [r for r in report['results'] if r['case'] == '-'.join((mode, note, loader, override))]
                    cmd = list(old['command'])
                    cmd[-1] = str(actual_app)
                    trace = folder / (f'{writer}-{loader}-{override}.trace')
                    cmd[cmd.index('-o')+1] = str(trace)
                    proc = subprocess.run(cmd, capture_output=True, text=True, env={'PATH':'/usr/bin:/bin', 'LC_ALL':'C'})
                    selection = dict(line.split('=', 1) for line in proc.stdout.splitlines())
                    probes = [line for line in trace.read_text().splitlines() if original['first'] in line and 'libz.so.1' in line]
                    direct = cache_event in proc.stderr
                    assert proc.returncode == 0 and selection == old['selected'] and len(probes) == len(old['probes']) and direct == old['exact_debug'], (cmd, selection, probes)
                    row['runs'].append(dict(writer=writer, loader=loader, override=override, returncode=proc.returncode,
                                            selected=selection, probes=probes, exact_debug=direct, trace_sha256=sha(trace)))
        results.append(row)
    return results


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='soname-resolver-') as folder:
        print(json.dumps(check(Path(folder), *(Path(a).resolve(strict=True) for a in sys.argv[1:])), indent=2))
