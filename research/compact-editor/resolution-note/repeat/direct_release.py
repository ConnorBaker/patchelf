"""Verify a published standalone proof distribution from clean Git sources."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory, TemporaryFile

REPO = Path(__file__).resolve().parents[4]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def measurements(editor, distribution, receipt_path=None):
    proofs = editor / 'proofs'
    lib = editor / '.lake/build/lib/lean'
    proof_lib = proofs / '.lake/build/lib/lean'
    batteries = proofs / '.lake/packages/batteries'
    tools = [Path('Batteries/Tactic/OpenPrivate'), Path('Batteries/Lean/LawfulMonad')]
    tracked = subprocess.check_output(['git', 'ls-tree', '-rz', '--name-only', distribution, 'editor'], cwd=REPO)
    paths = {editor.parent / os.fsdecode(n) for n in tracked.split(b'\0') if n}
    proof_inputs = {f for f in paths if f.is_relative_to(proofs)}
    project = {f for f in paths - proof_inputs if not f.is_relative_to(editor / 'tests')} - {
        editor / '.gitignore', editor / 'README.md'}
    lake = editor / 'lakefile.lean'
    sources = {f for f in project if f.suffix == '.lean' and f != lake}
    native = project - sources - {lake, editor / 'lake-manifest.json', editor / 'lean-toolchain'}
    if not native or any(f.suffix not in {'.c', '.cc', '.cpp', '.cxx', '.h', '.hpp'} for f in native):
        raise ValueError(f'unclassified native build inputs: {native}')
    clients = {f for f in proof_inputs if f.suffix == '.lean' and f != proofs / 'Audit.lean'}
    pending, main = {editor / 'Main.lean'}, set()
    while pending:
        p = pending.pop()
        main.add(p)
        deps = subprocess.check_output(['lean', '--deps', p], cwd=editor, text=True,
                                       env=dict(os.environ, LEAN_PATH=str(lib))).splitlines()
        direct = {editor / f.relative_to(lib).with_suffix('.lean') for f in map(Path, deps) if f.is_relative_to(lib)}
        pending.update(direct - main)
    def lines(paths):
        return sum(len(p.read_bytes().splitlines()) for p in paths)
    def fingerprint(paths):
        h = hashlib.sha256()
        for f in sorted(paths):
            h.update(f.relative_to(editor).as_posix().encode() + b'\0' + bytes.fromhex(sha(f)))
        return h.hexdigest()
    proof_tools = [batteries / t.with_suffix('.lean') for t in tools]
    external = batteries / '.lake/build/lib/lean'
    tool_artifacts = [external / tools[0].with_suffix(s) for s in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')]
    tool_artifacts.append(external / tools[1].with_suffix('.olean'))
    result = dict(editor_sha256=sha(editor / '.lake/build/bin/patchelf'),
                cost=dict(main_closure=lines(main), product_proof_modules=lines(sources - main),
                          clients=lines(clients), C=lines(native), Lake=lines([lake])),
                bindings=dict(product=fingerprint(project), proofs=fingerprint(proof_inputs),
                              tools=fingerprint(proof_tools), product_interfaces=fingerprint(lib.rglob('*.olean')),
                              proof_interfaces=fingerprint([*proof_lib.rglob('*.olean'), *tool_artifacts])))
    if receipt_path:
        result['release_support'] = dict(proof_package=lines(proof_inputs - clients),
                                         product_pins=lines([editor / 'lake-manifest.json', editor / 'lean-toolchain']),
                                         verifier=lines([Path(__file__)]), receipt=lines([receipt_path]))
    return result


def verify(receipt, receipt_path=None):
    sdk = subprocess.check_output(['lean', '--version'], text=True).strip()
    if receipt['sdk'] not in (sdk, sdk.partition(',')[0]):
        raise ValueError("selected release requires its pinned Lean SDK")
    subprocess.run(['git', 'diff', '--exit-code', receipt['commit'], receipt['distribution'], '--',
                    'editor', ':(exclude)editor/proofs', ':(exclude)editor/tests', ':(exclude)editor/README.md',
                    ':(exclude)editor/.gitignore'],
                   cwd=REPO, check=True)
    with TemporaryDirectory(prefix='patchelf-proof-release-') as tmp, TemporaryFile() as archive:
        subprocess.run(['git', 'archive', receipt['distribution'], 'editor'], cwd=REPO, stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tree:
            tree.extractall(tmp, filter='data')
        editor = Path(tmp) / 'editor'
        subprocess.run(['./proofs/check'], cwd=editor, check=True)
        subprocess.run(['lake', 'build', 'patchelf'], cwd=editor, check=True)
        if 'release_support' in receipt and receipt_path is None:
            raise ValueError("release cost verification requires the receipt file")
        path = receipt_path if 'release_support' in receipt else None
        for key, actual in measurements(editor, receipt['distribution'], path).items():
            if actual != receipt[key]:
                raise ValueError(f'{key} differs: {actual}')
    print(f"Verified {receipt['distribution']} against product {receipt['commit']}")


if __name__ == '__main__':
    receipt_path = Path(sys.argv[1])
    verify(json.loads(receipt_path.read_text()), receipt_path)
