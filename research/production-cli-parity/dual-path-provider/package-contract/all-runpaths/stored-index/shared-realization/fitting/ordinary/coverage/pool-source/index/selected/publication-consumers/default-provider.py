"""Read the installed file and the effect of DF_1_NODEFLIB in fresh loader processes."""
import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WORKLOAD = HERE.parent / 'moved-versions/after-clean/native-load.py'


def registered():
    paths = {line.split()[-1] for line in Path('/proc/self/maps').read_text().splitlines()}
    return [Path(p) for p in paths if Path(p).name == 'libpthread.so.0']


def child(image):
    before = registered()
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        try:
            runpy.run_path(str(WORKLOAD))['load'](image)
        except OSError as error:
            if 'libpthread.so.0: cannot open shared object file' not in str(error):
                raise
            status = str(error)
        else:
            status = 'loaded'
    return dict(before=list(map(str,before)), after=list(map(str,registered())),
                workload=output.getvalue().splitlines(), status=status)


def inspect(native_outputs, system):
    reference = json.loads((HERE/'default-provider.json').read_text())
    dynamic = runpy.run_path(str(HERE.parent/'check-soname-suffix.py'))['dynamic']
    cases = {}
    with tempfile.TemporaryDirectory(prefix='patchelf-provider-default-') as tmp:
        pkg = Path(tmp)/'pkg'
        image = pkg/'plugins/libzstd.so.1'
        private = pkg/'lib/libpthread.so.0'
        image.parent.mkdir(parents=True)
        private.parent.mkdir()
        for offset, path in native_outputs.items():
            data = path.read_bytes()
            assert hashlib.sha256(data).hexdigest() == reference['cases'][f'{offset}-actual']['sha256']
            row, spelling, _ = dynamic(data)
            assert spelling(15) == '$ORIGIN/../lib'
            _, flags, cell = row(0x6ffffffb)
            assert flags == 1
            forged = bytearray(data)
            struct.pack_into('<Q',forged,cell,flags | 0x800)
            assert [i for i,(old,new) in enumerate(zip(data,forged,strict=True)) if old!=new] == [1045593]
            for name, payload in [('actual',data),('forged',forged)]:
                image.write_bytes(payload)
                readings = {}
                for context in ['default','private','resident']:
                    env = {'LC_ALL':'C'}
                    if context == 'private':
                        shutil.copyfile(system,private)
                    if context == 'resident':
                        env['LD_PRELOAD'] = str(system)
                    run = subprocess.run([sys.executable,'-IS',__file__,'child',image,
                                          str(row(0x6ffffff0)[1])],env=env,capture_output=True,
                                         text=True,timeout=15,check=True)
                    result = json.loads(run.stdout)
                    before,after = result.pop('before'),result.pop('after')
                    assert bool(before) == (context=='resident')
                    if name=='forged' and context=='default':
                        assert result['status']!='loaded' and result['workload']==['before dlopen']
                        assert not after
                        result['provider'] = None
                    else:
                        assert result['status']=='loaded' and result['workload'][2].startswith('10507 15000 ')
                        [provider] = after
                        assert Path(provider).samefile(private if context=='private' else system)
                        result['provider'] = 'private' if context=='private' else 'system'
                    result['initially_resident'] = bool(before)
                    readings[context] = result
                    if private.exists():
                        private.unlink()
                cases[f'{offset}-{name}'] = dict(sha256=hashlib.sha256(payload).hexdigest(),contexts=readings)
    return dict(glibc=os.confstr('CS_GNU_LIBC_VERSION'),machine=os.uname().machine,
                provider=hashlib.sha256(system.read_bytes()).hexdigest(),cases=cases)


if __name__=='__main__':
    if sys.argv[1]=='child':
        print(json.dumps(child(Path(sys.argv[2]))))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        for option in ['installed', 'native', 'provider']:
            parser.add_argument('--'+option,type=Path,required=True)
        args = parser.parse_args()
        fixtures = runpy.run_path(str(HERE/'replay.py'))
        assert fixtures['sha'](args.installed.read_bytes()) == fixtures['INSTALLED']
        assert fixtures['sha'](args.native.read_bytes()) in {
            'f359b786abbd4dc6e65a0736dc4db3130d62f6952660248f4549579b22499543',
            '1c02bc1a2362f6d6af0de094bce1b7c07e9cd2b78dd2c7ce35f25ae788736f85',
        }
        with tempfile.TemporaryDirectory(prefix='patchelf-default-inputs-') as tmp:
            outputs = {}
            data = fixtures['zero_comment'](args.installed)
            for offset in (40, 43):
                src = Path(tmp)/f'original-{offset}'
                dst = Path(tmp)/f'published-{offset}'
                src.write_bytes(fixtures['enroll_header_byte'](data,offset))
                subprocess.run([args.native.resolve(),'--force-rpath','--set-rpath',
                                '$ORIGIN/../lib','--output',dst,src],check=True)
                outputs[str(offset)] = dst
            print(json.dumps(inspect(outputs,args.provider.resolve()),indent=2))
