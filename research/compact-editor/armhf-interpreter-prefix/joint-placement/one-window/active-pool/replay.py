"""Compare active DT_STRTAB permissions on the same original and ordinary commands."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import resource
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FAMILY = runpy.run_path(str(HERE.parent/'eof-backing/replay.py'))
INTERP, PATH = FAMILY['I'], FAMILY['P']


def compare(args, work):
    def run(argv):
        return subprocess.run(argv, cwd=work, capture_output=True, timeout=30, env={'LC_ALL':'C'})

    probe = {}
    for mode in ('load','store'):
        cpp = ['-DSTORE'] if mode == 'store' else []
        run([args.clang,'--target=i386-linux-gnu',*cpp,'-c',HERE/'probe.S','-o','probe.o']).check_returncode()
        run([args.lld,'-m','elf_i386','--oformat=binary','-Ttext=0','-e','_start','probe.o','-o','probe.bin']).check_returncode()
        probe[mode] = (work/'probe.bin').read_bytes()
    assert len(probe['load']) == len(probe['store']) == 111
    assert sum(x != y for x,y in zip(probe['load'],probe['store'])) == 2

    guest = work/'guest'
    (guest/'lib').mkdir(parents=True)
    (guest/'foo').mkdir()
    shutil.copy2(args.loader,guest/'lib/ld-linux.so.2')
    (guest/'lib'/Path(INTERP.decode()).name).symlink_to('ld-linux.so.2')
    shutil.copy2(args.libc,guest/'foo/libc.so.6')
    def execute(file, old=False):
        search = ['-E','LD_LIBRARY_PATH=/foo'] if old else []
        return run([args.qemu,'-L',guest,*search,file]).returncode

    stock = (HERE.parents[5]/'tests/no-rpath-prebuild/no-rpath-i386').read_bytes()
    four = FAMILY['guest_source'](stock,True)
    selected = {'cpp':args.cpp,'selected':args.selected,'rw':args.rw,'rx':args.rx}
    results = {}
    for case, body in {'four':four, **{k:FAMILY['s']['replace_entry'](four,v) for k,v in probe.items()}}.items():
        src = work/'input'
        src.write_bytes(body)
        src.chmod(0o755)
        data = {'input':sha256(body).hexdigest(),'original_exit':execute(src,True)}
        for label, editor in selected.items():
            dest = work/'edited'
            dest.write_bytes(b'prior')
            dest.chmod(0o755)
            edited = run([editor,'--page-size','4096','--print-interpreter','--set-interpreter',INTERP,
                          '--set-rpath',PATH,'--output',dest,src])
            assert edited.stdout == b'/lib/ld-linux.so.2\n'
            raw = dest.read_bytes()
            if edited.returncode:
                assert label == 'selected' and raw == b'prior'
                data[label] = {'status':edited.returncode,'diagnostic':edited.stderr.decode().strip()}
                continue
            elf = FAMILY['E'](raw)
            assert elf.interp() == INTERP and elf.strings()[1] == [(29,PATH.decode()),(1,'libc.so.6')]
            reread = run([editor,'--print-interpreter','--print-rpath','--print-needed',dest])
            assert reread.returncode == 0 and reread.stdout == INTERP+b'\n'+PATH+b'\nlibc.so.6\n'
            data[label] = {'status':0,'size':len(raw),'sha256':sha256(raw).hexdigest(),
                           'pt_dynamic':elf.program(2)[1][2],'headers':len(elf.programs),'exit':execute(dest)}
        results[case] = data
    assert [results[k]['original_exit'] for k in ('four','load','store')] == [0,77,-11]
    for label, expected in [('cpp',[1,77,77]),('rw',[0,77,77]),('rx',[0,77,-11])]:
        assert [results[k][label]['exit'] for k in ('four','load','store')] == expected
    return results


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    for name in ('cpp','selected','rw','rx','qemu','loader','libc','clang','lld'):
        cli.add_argument(name, type=lambda s:Path(s).resolve())
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix='elf-active-pool-') as tmp:
        print(json.dumps(compare(cli.parse_args(),Path(tmp)),indent=2))
