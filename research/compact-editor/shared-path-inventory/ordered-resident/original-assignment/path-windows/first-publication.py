"""Check the first-assignment and default-page source-admission comparison."""
import argparse
import os
import runpy
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
previous = '9db3d4adf8b6cc0d8835c6ed9384263aa50218ea'
current = '0294d753df528212a225b3595c1441b82a4ca3ea'


def source(commit, path):
    return subprocess.check_output(['git', '-C', repo, 'show', commit + ':' + path], text=True)


def original(name):
    return source(previous, 'editor/proofs/' + name + '.lean')


def materialize(work):
    # Keep the historical programs. Generalization of fromAssignment needs only Or.inl on its old proof.
    stage = original('WheelStage')
    prior = stage[:stage.index('namespace Wheel')].replace('import WheelDirectory', 'import Slot\nimport NixPackage\nimport WheelStage')
    writes = stage[stage.index('def withWrites'):stage.index('def withNames')]
    assert writes.count(')) fixed') == 1
    prior += 'open Wheel\nnamespace Prior\n' + writes.replace(')) fixed', ')) (.inl fixed)') + 'open FitPath\n'
    path = original('PathConstruction')
    prior += path[path.index('def fitting ('):].replace('Wheel.withWrites', 'Prior.withWrites').replace('end FitPath', 'end Prior')
    slot = original('Slot')
    prior += slot[slot.index('open Editor'):slot.index('/-- The public edit')]
    slot = slot[slot.index('private def fittingAction'):]
    prior += slot.replace('private def fittingAction', 'def beforeAction').replace('match fittingAction', 'match beforeAction').replace('FitPath.fitting', 'Prior.fitting').replace('qualifiedAction', 'beforeOrdered').replace('def qualify', 'def beforeQualify')
    package = original('NixPackage')
    prior += 'namespace NixFixup\nopen private NixFixup.wanted from NixPackage\n'
    prior += package[package.index('variable {m'):package.index('private abbrev wanted')]
    plan = package[package.index('def planM '):package.index('/-- Every unchanged input')]
    prior += plan.replace('def planM ', 'def beforePlan ').replace(':= wanted', ':= NixFixup.wanted').replace('FitPath.fitting', 'Prior.fitting')
    prior += package[package.index('def construct '):].replace('def construct ', 'def beforeConstruct ').replace('← planM', '← beforePlan')
    fixup = original('NixFixup')
    prior += 'namespace NixFixup\n' + fixup[fixup.index('def fromOriginal'):].replace('def fromOriginal', 'def beforeFrom').replace('Fit.qualifiedAction', 'Fit.beforeOrdered')
    # Reuse the established positive-construction lifting lemma on the unchanged singleton Nix implementation.
    historical = source(previous, 'research/compact-editor/raw-provider/nix-fixup/multiple/inclusion/NixAdmission.lean')
    prior += historical[historical.index('namespace NixFixup'):historical.index('def priorResult')]
    prior += historical[historical.index('private def Positive'):historical.index('theorem allPrevious')] + 'end NixFixup\n'
    (work/'FirstPublicationPrior.lean').write_text(prior)
    shutil.copyfile(here/'FirstPublication.lean', work/'FirstPublication.lean')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('editor', type=Path, help='editor directory at the exact comparison revision')
    parser.add_argument("--packages", action="store_true", help="also build the GNU package and run its consumers")
    args = parser.parse_args()
    editor = args.editor.resolve()
    inputs = subprocess.check_output(['git', '-C', repo, 'ls-tree', '-r', '--name-only', current, 'editor'], text=True).splitlines()
    for f in inputs:
        if f.endswith(('.lean', '.cpp', '.toml', '/lean-toolchain', '/lake-manifest.json')):
            assert (editor/Path(f).relative_to('editor')).read_text() == source(current, f), f
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    proofs = editor/'proofs'
    subprocess.run(['lake','build','Audit'], cwd=proofs, env=env, check=True)
    subprocess.run(['lake','env','leanchecker','--fresh','Audit'], cwd=proofs, env=env, check=True)
    with tempfile.TemporaryDirectory(prefix='patchelf-first-publication-') as directory:
        work = Path(directory)
        materialize(work)
        le = subprocess.check_output(['lake','env','printenv','LEAN_PATH'], cwd=proofs, env=env, text=True).strip()
        env['LEAN_PATH'] = os.pathsep.join([str(work), le])
        for n in ['FirstPublicationPrior','FirstPublication']:
            subprocess.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=1500000','-o',n+'.olean',n+'.lean'], cwd=work, env=env, check=True)
        subprocess.run(['leanchecker','--fresh','FirstPublication'], cwd=work, env=env, check=True)
        if args.packages:
            native_env = dict(env)
            native_env.pop('LEAN_PATH')
            subprocess.run(['lake','build','patchelf'], cwd=editor, env=native_env, check=True)
            packages = work/'packages'
            packages.mkdir()
            runpy.run_path(str(here/'published-packages.py'))['check'](editor, packages, None)
            subprocess.run(['lean','-DwarningAsError=true',here/'FirstPublicationCases.lean'],
                           cwd=work, env=env | {'PACKAGE':str(packages)}, check=True)


if __name__ == '__main__':
    main()
