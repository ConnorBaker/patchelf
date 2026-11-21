import hashlib, json, os, pathlib, struct, subprocess, tempfile, sys, gzip
from pathlib import Path
sha = lambda b: hashlib.sha256(b).hexdigest()

def read(b):
    cls = b[4]
    assert b[:4] == b'\x7fELF' and b[5] == 1 and (cls in (1, 2))
    u = lambda f, o: struct.unpack_from('<' + f, b, o)
    if cls == 2:
        ph, sh = u('QQ', 32)
        ps, pn, ss, sn, names = u('HHHHH', 54)
        sf = 'IIQQQQIIQQ'
        pf = 'IIQQQQQQ'
        df = 'QQ'
        ix = (2, 3, 5)
    else:
        ph, sh = u('II', 28)
        ps, pn, ss, sn, names = u('HHHHH', 42)
        sf = 'IIIIIIIIII'
        pf = 'IIIIIIII'
        df = 'II'
        ix = (1, 2, 4)
    seg = [u(pf, ph + i * ps) for i in range(pn)]
    sections = [u(sf, sh + i * ss) for i in range(sn)]

    def rows(at, n):
        r = []
        for o in range(at, at + n, struct.calcsize('<' + df)):
            k, v = u(df, o)
            if k == 0:
                return r
            r.append((k, v))
        raise ValueError('unterminated table')

    def selected(r, p, n):
        pool = b[p:p + n]
        return [[k, pool[v:pool.index(b'\x00', v)].decode()] for k, v in r if k in (1, 14, 15, 29, 1879047932, 1879047931, 2147483645, 2147483647, 1879047930)]
    sd, = [x for x in sections if x[1] == 6]
    sp = sections[sd[6]]
    sec = selected(rows(sd[4], sd[5]), sp[4], sp[5])
    d, = [x for x in seg if x[0] == 2]
    po, va, fs = ix
    rr = rows(d[po], d[fs])
    v = dict(rr)[5]
    size = dict(rr)[10]
    at, = {x[po] + v - x[va] for x in seg if x[0] == 1 and x[va] <= v and (v + size <= x[va] + x[fs])}
    mapped = selected(rr, at, size)
    return dict(abi=b[7], abiVersion=b[8], machine=u('H', 18)[0], section=sec, mapped=mapped)

def fixture(stage):
    ref = '2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'
    return [(Path('/nix/store/ps20z0si9yp6zyk8101hp6mvhz2zfmip-nix-pgo-2.36.0pre20261113_602cd88/bin/nix'), None), (stage / 'i386', subprocess.check_output(['git', 'show', ref]))]

def main():
    exe = {}
    fds = []
    for key, h in [('f400', '9dd83a9b984a37dd32a8ead175d4e5bd6e405da4a9c9d382165d7483ace3a54f'), ('67eb', '08a46e0f7a43604c0512d64abea6147eb86c276bfc5144dc0acaca7da301df24')]:
        fd = os.memfd_create(key)
        fds.append(fd)
        subprocess.run(['zstd', '-qdc', Path.home() / '.cache/patchelf-research/verified-native' / h / 'patchelf.zst'], stdout=fd, check=True)
        os.lseek(fd, 0, 0)
        assert hashlib.file_digest(os.fdopen(os.dup(fd), 'rb'), 'sha256').hexdigest() == h
        exe[key] = f'/proc/self/fd/{fd}'
    exe['cpp'] = Path.home() / '.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
    assert sha(exe['cpp'].read_bytes()) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    result = {}
    with tempfile.TemporaryDirectory() as t:
        t = Path(t)
        for src, data in fixture(t):
            if data is not None:
                src.write_bytes(data)
            orig = src.read_bytes()
            a = read(orig)
            label = 'i386' if data else 'nix'
            base = next((n for k, n in a['section'] if k in (15, 29)), '')
            target = (base + ':' if base else '') + '$ORIGIN/libs'
            assert base != target
            k = result.setdefault(label, dict(source=sha(orig), before=a, request=target, editors={}))
            assert k['source'] == sha(orig) and k['before'] == a and (k['request'] == target)
            for ed, cmd in exe.items():
                results = k['editors'].setdefault(ed, {})
                for name, ops in [('abi-path', ['--set-os-abi', 'linux', '--set-rpath', target]), ('path-abi', ['--set-rpath', target, '--set-os-abi', 'linux']), ('with-prints', ['--print-os-abi', '--set-os-abi', 'linux', '--print-rpath', '--set-rpath', target]), ('unknown', ['--set-rpath', target, '--set-os-abi', 'NotAnABI']), ('abi-only', ['--set-os-abi', 'linux']), ('path-only', ['--set-rpath', target])]:
                    out = t / f'{label}-{ed}-{name}'
                    out.write_bytes(b'sentinel')
                    out.chmod(488)
                    r = subprocess.run([cmd, *ops, '--output', out, src], pass_fds=tuple(fds), capture_output=True)
                    b = out.read_bytes()
                    row = dict(rc=r.returncode, stdout=r.stdout.decode(), stderr=r.stderr.decode(), output=sha(b), mode=oct(out.stat().st_mode & 511))
                    results[name] = row
                    if b != b'sentinel':
                        val = row['reopened'] = read(b)
                        row['satisfied'] = val['abi'] == 3 and val['abiVersion'] == a['abiVersion'] and all(([n for n in val[w] if n[0] in (15, 29)] == [[29, target]] and [n for n in val[w] if n[0] not in (15, 29)] == [n for n in a[w] if n[0] not in (15, 29)] for w in ['section', 'mapped']))
                        if name == 'abi-only':
                            row['satisfied'] = val == a | {'abi': 3}
                        if name == 'path-only':
                            row['satisfied'] = val['abi'] == a['abi'] and val['abiVersion'] == a['abiVersion'] and all(([n for n in val[w] if n[0] in (15, 29)] == [[29, target]] and [n for n in val[w] if n[0] not in (15, 29)] == [n for n in a[w] if n[0] not in (15, 29)] for w in ['section', 'mapped']))
                        if label == 'nix' and name == 'abi-path':
                            guest = subprocess.run([out, '--version'], capture_output=True, timeout=12)
                            row['version'] = [guest.returncode, guest.stdout.decode(), guest.stderr.decode()]
                    print(label, ed, name, row['rc'], row.get('satisfied'), row['stderr'][:75], flush=True)
            assert orig == src.read_bytes()
    for fd in fds:
        os.close(fd)
    Path(sys.argv[1]).write_text(json.dumps(result, indent=2) + '\n')
if __name__ == '__main__':
    main()
