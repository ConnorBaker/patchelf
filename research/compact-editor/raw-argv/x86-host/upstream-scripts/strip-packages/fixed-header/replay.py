"""Run two privately built 17b candidates on the original Ubuntu arm64 packages."""
from pathlib import Path
import argparse, ast, ctypes, gzip, hashlib, json, subprocess, tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('disjoint', type=Path)
parser.add_argument('effective', type=Path)
parser.add_argument('--amd64-gzip', type=Path)
parser.add_argument('--record', type=Path)
args = parser.parse_args()
editors = {k: getattr(args, k).resolve() for k in ['disjoint', 'effective']}
historical = json.load(gzip.open(here.parent/'observations.json.gz'))['gzip']

def hashfile(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

# Match distro.py's whole-component request without its architecture-specific runner.
def package_path(length):
    parts = ['$ORIGIN/lib']
    while len(':'.join(parts)) < length:
        parts.append(f'$ORIGIN/../plugins/plugin-{len(parts)-1:04d}/lib')
    return ':'.join(parts)

def check(command, **options):
    return subprocess.check_output(command, **options)

with tempfile.TemporaryDirectory(prefix='pht-stable-replay-') as td:
    d = Path(td)
    result = {'editors': {k: hashfile(p) for k,p in editors.items()}, 'cases': {}, 'fallback': {}}
    path = package_path(8192)
    (d/'path').write_text(path)
    check(['gcc','-fPIC','-fno-asynchronous-unwind-tables','-c',here/'lib.c','-o',d/'lib.o'])
    linked = d/'coherent.so'
    check(['ld.bfd','-shared','-T',here/'coherent.ld','--hash-style=gnu','-rpath','$ORIGIN/r',d/'lib.o','-o',linked])
    assert ctypes.CDLL(str(linked)).value(3) == 11
    result['linked'] = hashfile(linked)
    for role, exe in editors.items():
        public = json.loads(check(['python3',here/'positive.py',d,exe]))
        issued = d/f'coherent.{role}'
        slim = d/f'coherent.{role}.slim'
        check([exe,'--set-rpath',path,'--output',issued,linked])
        check(['strip','-o',slim,issued])
        for artifact in [issued,slim]:
            assert ctypes.CDLL(str(artifact)).value(3) == 11
            assert check([exe,'--print-rpath',artifact]) == path.encode()+b'\n'
        result['cases'][role] = {'packages': public, 'linked': hashfile(issued), 'stripped': hashfile(slim)}
        fallback = d/'fallback'
        for arch,src,n in [('arm64',Path('/usr/bin/gzip'),66000),('amd64',args.amd64_gzip,8192)]:
            if src is None: continue
            baseline = historical[arch+'-selected'][str(n)]
            assert hashfile(src) == baseline['original']['file_sha256']
            check([exe,'--set-rpath',package_path(n),'--output',fallback,src])
            assert hashfile(fallback) == baseline['emitted']['file_sha256']
            result['fallback'][arch] = hashfile(fallback)
    result['pages'] = ast.literal_eval(check(['python3',here/'pages.py',d],text=True))
text = json.dumps(result,indent=2,sort_keys=True)+'\n'
if args.record:
    args.record.write_text(text)
else:
    reference = json.loads((here/'results.json').read_text())
    if args.amd64_gzip is None:
        reference['fallback'].pop('amd64')
    assert json.loads(text) == reference
    print('Both candidates match the package, provider, strip and page observations.')
