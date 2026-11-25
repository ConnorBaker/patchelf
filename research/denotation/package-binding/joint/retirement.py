"""The old RUNPATH as a Nix reference, a retained SONAME, or a future dependency."""
from pathlib import Path
import os
import shutil
import struct
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'fixed'))
import retained


def checkout(root, path):
    root.mkdir()
    before = retained.BASE
    try:
        retained.BASE = path
        return retained.prepare(root)
    finally:
        retained.BASE = before


def bindings(file):
    return sp.check_output([sys.executable, '-c',
        'import ctypes as c,sys; d=c.CDLL(sys.argv[1]); print(d.call(),d.retained())', file],
        env={'PATH': os.defpath}, text=True).strip()


def experiment(work, invoke, scanner):
    result = {}
    eligible = '1' * 31 + 'a-retired'
    root = work / 'nix'
    src, soname_field, *_ = checkout(root, retained.BASE + ':/nix/store/' + eligible)
    strings = retained.sections(src)['.dynstr']
    idx = src[strings[4]:strings[4]+strings[5]].index(eligible.encode()+b'\0')
    for shared in [False, True]:
        original = root / ('shared-original.so' if shared else 'original.so')
        b = bytearray(src)
        if shared:
            struct.pack_into('<Q', b, soname_field, idx)
        original.write_bytes(b)
        got = original.with_suffix('.joint.so')
        selected = original.with_suffix('.selected.so')
        invoke(original, got, retained.OLD, retained.NEW, retained.MOVED)
        sp.run([retained.EDITOR, '--set-rpath', retained.MOVED, '--replace-needed', retained.OLD, retained.NEW,
                '--output', selected, original], check=True)
        scans = [sp.check_output([scanner, file, eligible], text=True).splitlines()
                 for file in [original, got, selected]]
        assert scans == [[eligible[:32]], [eligible[:32]] if shared else [], [eligible[:32]] if shared else []], scans
        calls = [bindings(file) for file in [original, got, selected]]
        sonames = [retained.headers(file)['SONAME'] for file in [original, got, selected]]
        assert calls == ['35 3']*3 and sonames == [[eligible if shared else 'client.so']]*3
        result['shared SONAME' if shared else 'private RUNPATH'] = dict(eligible=scans, calls=calls, sonames=sonames)
    return result


def lost_offer(work, invoke):
    root = work / 'future'
    wanted = 'libfuture-spelling.so'
    before = retained.BASE + ':' + wanted
    src, *_ = checkout(root, before)
    file = root / 'client.so'
    needed = root / 'new' / wanted
    shutil.copyfile(root / 'new' / retained.NEW, needed)
    verdict = invoke(file, root / 'declined.so', retained.OLD, wanted, retained.MOVED, ok=False, policy="hard")
    assert 'no compatible' in verdict or 'incompatible forced' in verdict, verdict
    secs = retained.sections(src)
    pool = secs['.dynstr']
    contents = src[pool[4]:pool[4]+pool[5]]
    ix = contents.index(wanted.encode()+b'\0')
    dyn = secs['.dynamic']
    [word] = [p+8 for p in range(dyn[4],dyn[4]+dyn[5],dyn[9]) if struct.unpack_from('<Q',src,p)[0]==1]
    version = secs['.gnu.version_r'][4]+4
    b = bytearray(src)
    struct.pack_into('<Q',b,word,ix)
    struct.pack_into('<I',b,version,ix)
    base = pool[4]+contents.index(before.encode()+b'\0')
    new_path = retained.MOVED.encode()+b'\0'
    b[base:base+len(new_path)] = new_path
    candidate = root / 'reserved.so'
    candidate.write_bytes(b)
    chosen = root / 'selected.so'
    sp.run([retained.EDITOR, '--set-rpath', retained.MOVED, '--replace-needed', retained.OLD, wanted,
            '--output', chosen, file], check=True)
    observations = []
    corrected = root / "corrected.so"
    invoke(file,corrected,retained.OLD,wanted,retained.MOVED,policy="soft")
    for f in (candidate, chosen, corrected):
        rows = [retained.client(f, watched=name) for name in ('api','left','right')]
        assert all(r['owner']==wanted and r['needed_order']==[wanted] and r['runpath']==[retained.MOVED] for r in rows)
        assert [r['version'] for r in rows]==['V1','V1','V2']
        assert bindings(f)=='35 3'
        observations.append(dict(bytes=f.stat().st_size, needed=wanted, versions=[r['version'] for r in rows],
                                 path=retained.MOVED, calls='35 3'))
    assert corrected.read_bytes() == candidate.read_bytes() and corrected.stat().st_size == len(src)
    slots = [str(retained.client(file,watched=s)['slot']) for s in ('api','left','right')]
    positions = sp.check_output([sys.executable,'-B',HERE.parent/'versioned-call.py',
        '--inspect',corrected,needed,*slots],text=True,env={'PATH':os.defpath}).strip()
    assert positions == '66660 66676 66684 35 3'
    corr = corrected.read_bytes()
    assert struct.unpack_from('<Q',corr,word)[0]==struct.unpack_from('<I',corr,version)[0]==ix
    return dict(index=ix, initial_path=before, slots=slots, got_and_calls=positions, word=word, version_word=version,
                reason=verdict, original=retained.sha(file), reserved=observations[0],
                selected=observations[1], corrected=observations[2], corrected_sha256=retained.sha(corrected))
