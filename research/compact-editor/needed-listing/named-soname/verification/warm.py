"""Replay a real incremental upgrade of the file-action proof."""
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

repo = Path(__file__).resolve().parents[5]
env = os.environ.copy()
env.pop('LEAN_PATH', None)


def archive(revision, folder):
    data = subprocess.check_output(['git', 'archive', revision, '--', 'editor'], cwd=repo)
    with tarfile.open(fileobj=io.BytesIO(data)) as src:
        src.extractall(folder, filter='data')


def lake(editor, *args, success=True):
    result = subprocess.run(['lake', *args], cwd=editor, env=env, capture_output=True, text=True)
    if (result.returncode == 0) != success:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout + result.stderr


with TemporaryDirectory(prefix='patchelf-warm-main-import-') as tmp:
    stage = Path(tmp)
    editor = stage / 'editor'
    archive('d2591cc91', stage)
    origin = repo / 'editor/proofs/.lake/packages/batteries'
    assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=origin).strip() == b'4af7237d146261353907b06a01b6f3fc06cfa067'
    shutil.copytree(origin, editor / 'proofs/.lake/packages/batteries', symlinks=True)
    target = ['-d', 'proofs', 'build', '+ClearFile:olean']
    check = ['-d', 'proofs', 'env', 'leanchecker', '--fresh', 'ClearFile']
    trace = editor / 'proofs/.lake/build/lib/lean/OneInput.trace'
    for revision in ['d2591cc91', '4d139b33c', '1ae46bcf2']:
        if revision != 'd2591cc91':
            archive(revision, stage)
        if revision != '1ae46bcf2':
            lake(editor, 'build', '+Main:olean')
        lake(editor, *target)
        fixed = revision == '1ae46bcf2'
        assert ('Main:importAllArts' in str(json.loads(trace.read_text())['inputs'])) == fixed
        failed = revision == '4d139b33c'
        report = lake(editor, *check, success=not failed)
        if failed:
            assert 'CommandLaw.clear_fixed_mode' in report and 'Editor.Dynamic.soname' in report
        print(revision, 'tracks Main' if fixed else 'omits Main',
              'kernel caught stale ClearFile' if failed else 'kernel passed', flush=True)
