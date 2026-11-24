"""Build and install real .conda packages on GNU/Linux, tracing the chosen editor."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def build(root, role):
    from conda_build import api
    from conda_build.config import Config

    config = Config(croot=str(root / ('build-' + role)), output_folder=str(root / ('out-' + role)),
                    activate=False, anaconda_upload=False, channel_urls=[], override_channels=True,
                    set_build_id=False)
    api.build(str(root / ('recipe-' + role)), config=config, notest=True, variants={'python': '3.12'})


def run(args, **kwargs):
    return subprocess.run(args, capture_output=True, text=True, **kwargs)


def check(root, role, env, installer):
    recipe = root / ('recipe-' + role)
    recipe.mkdir()
    extra = {'explicit': '  rpaths_patcher: patchelf', 'LIEF': '  rpaths_patcher: LIEF',
             'LIEF-rpath': '  rpaths_patcher: LIEF', 'disabled': '  binary_relocation: false'}
    (recipe / 'meta.yaml').write_text("package:\n  name: reloccondaprobe\n  version: '1.0'\nbuild:\n  number: 0\n" +
                                     extra.get(role, '') + '\n')
    shell = Path(__file__).with_name('build.sh').read_text()
    if role == 'LIEF-rpath':
        shell = shell.replace('/usr/bin/cc -x', '/usr/bin/cc -Wl,--disable-new-dtags -x')
    (recipe / 'build.sh').write_text(shell)
    trace = root / (role + '.trace')
    result = run(['strace', '-f', '-qq', '-s', '2048', '-e', 'execve', '-o', trace, sys.executable,
                  '-B', Path(__file__).resolve(), '--build', root, role], env=env)
    assert result.returncode == 0, (result.stdout, result.stderr)
    editor = str(root / 'tools/patchelf')
    calls = []
    for line in trace.read_text().splitlines():
        if ('execve("' + editor + '", [') in line:
            args = json.loads('[' + line.split('", [', 1)[1].split('], ', 1)[0] + ']')
            calls.append(args[1:-1] + [Path(args[-1]).name])
    readers = [c[-1] for c in calls if c[0] == '--print-rpath']
    setters = [c for c in calls if c[0] == '--force-rpath']
    names = ['condaanswer', 'libcondaanswer.so.1']
    assert sorted(readers) == ([] if role == 'disabled' else names), calls
    expected = [['--force-rpath', '--set-rpath', p, f] for p, f in zip(['$ORIGIN/../lib', '$ORIGIN/.'], names)]
    assert sorted(setters) == (sorted(expected) if role in ('default', 'explicit') else []), calls
    archive, = (root / ('out-' + role)).glob('*/*.conda')
    from conda_package_handling import api
    extracted = root / ('archive-' + role)
    api.extract(str(archive), str(extracted), components='info')
    paths = json.loads((extracted / 'info/paths.json').read_text())['paths']
    placeholders = {entry['_path']: len(entry.get('prefix_placeholder', '')) for entry in paths}
    rewrites_prefix = role in ('disabled', 'LIEF')
    assert all(bool(width) == rewrites_prefix for width in placeholders.values())
    installed = root / ('installed-' + role)
    install_env = dict(env, MAMBA_ROOT_PREFIX=str(root / 'mamba'), CONDA_PKGS_DIRS=str(root / ('cache-' + role)))
    install = run([installer, '--no-rc', 'create', '--offline', '-y', '-p', installed, archive], env=install_env)
    assert install.returncode == 0, (install.stdout, install.stderr)
    app = Path('bin/condaanswer')
    provider = Path('lib/libcondaanswer.so.1')
    headers = run(['readelf', '-dW', installed / app], check=True).stdout
    mode, path = re.search(r'\((R(?:UN)?PATH)\).*?\[(.*?)\]', headers).groups()
    relative = role in ('default', 'explicit', 'LIEF-rpath')
    assert (mode, path) == (('RPATH', '$ORIGIN/../lib') if relative else ('RUNPATH', str(installed / 'lib')))
    statuses = []
    def observe(prefix, expect):
        proc = run([prefix / app], env={'PATH': os.defpath, 'LC_ALL': 'C'}, cwd='/')
        assert proc.returncode == expect, (role, proc.returncode, proc.stderr)
        if expect == 127:
            assert 'libcondaanswer.so.1' in proc.stderr
        statuses.append(proc.returncode)
    def withdraw(prefix):
        parked = root / 'withdrawn-provider'
        (prefix / provider).rename(parked)
        observe(prefix, 127)
        parked.rename(prefix / provider)
    observe(installed, 73)
    withdraw(installed)
    moved = root / ('moved-' + role)
    installed.rename(moved)
    observe(moved, 73 if relative else 127)
    withdraw(moved)
    fresh = root / ('second-prefix-' + role)
    install = run([installer, '--no-rc', 'create', '--offline', '-y', '-p', fresh, archive], env=install_env)
    assert install.returncode == 0, (install.stdout, install.stderr)
    observe(fresh, 73)
    return dict(editor_calls=calls, archive_placeholder_lengths=placeholders, path_tag=mode, path=path, package_sha256=hashlib.sha256(archive.read_bytes()).hexdigest(),
                exit_codes=statuses, registered_package=(moved / 'conda-meta/reloccondaprobe-1.0-0.json').is_file())


if __name__ == '__main__':
    if sys.argv[1] == '--build':
        build(Path(sys.argv[2]), sys.argv[3])
    else:
        installer = shutil.which('micromamba')
        assert installer
        with TemporaryDirectory(prefix='conda-package-relocation-') as tmp:
            root = Path(tmp)
            for name in ('home', 'tools'):
                (root / name).mkdir()
            shutil.copyfile(sys.argv[1], root / 'tools/patchelf')
            (root / 'tools/patchelf').chmod(0o755)
            env = dict(os.environ, HOME=str(root / 'home'), CONDA_ROOT_PREFIX=str(root / 'empty'),
                       CONDA_PKGS_DIRS=str(root / 'cache'), CONDA_ENVS_PATH=str(root / 'envs'),
                       CONDA_SOLVER='classic', CONDA_OFFLINE='true', PATH=str(root / 'tools') + ':' + os.defpath)
            output = {r: check(root, r, env, installer) for r in ('default', 'explicit', 'LIEF', 'disabled', 'LIEF-rpath')}
            print(json.dumps(output, indent=2))
