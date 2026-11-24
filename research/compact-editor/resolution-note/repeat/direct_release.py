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


def measurements(editor):
    proofs = editor / 'proofs'
    lib = editor / '.lake/build/lib/lean'
    proof_lib = proofs / '.lake/build/lib/lean'
    batteries = proofs / '.lake/packages/batteries'
    tools = [Path('Batteries/Tactic/OpenPrivate'), Path('Batteries/Lean/LawfulMonad')]
    sources = list((editor / 'Editor').rglob('*.lean')) + [editor / 'Main.lean']
    clients = sorted(p for p in proofs.glob('*.lean') if p.name != 'Audit.lean')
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
    c, lake = editor / 'Editor/output.c', editor / 'lakefile.lean'
    project = sources + [c, lake, editor / 'lake-manifest.json', editor / 'lean-toolchain']
    proof_inputs = clients + [proofs / n for n in ('Audit.lean', 'lakefile.toml', 'lake-manifest.json', 'check')]
    proof_tools = [batteries / t.with_suffix('.lean') for t in tools]
    external = batteries / '.lake/build/lib/lean'
    tool_artifacts = [external / tools[0].with_suffix(s) for s in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')]
    tool_artifacts.append(external / tools[1].with_suffix('.olean'))
    return dict(editor_sha256=sha(editor / '.lake/build/bin/patchelf'),
                cost=dict(main_closure=lines(main), product_proof_modules=lines(set(sources) - main),
                          clients=lines(clients), C=lines([c]), Lake=lines([lake])),
                bindings=dict(product=fingerprint(project), proofs=fingerprint(proof_inputs),
                              tools=fingerprint(proof_tools), product_interfaces=fingerprint(lib.rglob('*.olean')),
                              proof_interfaces=fingerprint([*proof_lib.glob('*.olean'), *tool_artifacts])))


def verify(receipt):
    if receipt["sdk"] not in subprocess.check_output(["lean", "--version"], text=True):
        raise ValueError("selected release requires its pinned Lean SDK")
    subprocess.run(['git', 'diff', '--exit-code', receipt['commit'], receipt['distribution'], '--',
                    ':(glob)editor/*.lean', 'editor/Editor', 'editor/lean-toolchain', 'editor/lake-manifest.json'],
                   cwd=REPO, check=True)
    with TemporaryDirectory(prefix='patchelf-proof-release-') as tmp, TemporaryFile() as archive:
        subprocess.run(['git', 'archive', receipt['distribution'], 'editor'], cwd=REPO, stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tree:
            tree.extractall(tmp, filter='data')
        editor = Path(tmp) / 'editor'
        subprocess.run(['./proofs/check'], cwd=editor, check=True)
        subprocess.run(['lake', 'build', 'patchelf'], cwd=editor, check=True)
        for key, actual in measurements(editor).items():
            if actual != receipt[key]:
                raise ValueError(f'{key} differs: {actual}')
    print(f"Verified {receipt['distribution']} against product {receipt['commit']}")


if __name__ == '__main__':
    verify(json.loads(Path(sys.argv[1]).read_text()))
