"""Check AArch64 section-only RUNPATH with GNU ELF tools and a direct _DYNAMIC reader."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
EXPECTED = '522cb973d2a20e6b54933fc612053f30dcab5d4f1bf5479bc954d90a26016b4c'
ELF = runpy.run_path(str(HERE.parent/'foreign-path-inventory/active-storage/replay.py'))['ELF']


def run(work, args):
    def command(*argv, ok=True):
        result = subprocess.run(argv,cwd=work,capture_output=True)
        if ok: result.check_returncode()
        return result
    def path(name): return work/name
    def frozen(name):
        return subprocess.check_output(['git','-C',HERE,'show',UPSTREAM+':tests/'+name])
    cpp, selected, candidate = args.cpp.resolve(), args.selected.resolve(), args.candidate.resolve()
    assert sha256(candidate.read_bytes()).hexdigest() == EXPECTED
    if args.fixture:
        path('original').write_bytes(args.fixture.read_bytes())
    else:
        path('void.c').write_bytes(frozen('void.c'))
        path('source.ld').write_bytes(frozen('phdr-corruption.ld'))
        command('cc','-g','-O2','-nostdlib','-shared','-Wl,-Tsource.ld','void.c','-o','original')
    def observe(file, wanted):
        ph = command('readelf','-lW',file).stdout
        assert ph.count(b'PHDR') == 1 and b' DYNAMIC ' not in ph
        assert b'There is no dynamic section' in command('readelf','-d',file).stdout
        dump = command('objdump','-p',file).stdout
        assert b'Dynamic Section:' in dump and (wanted in dump if wanted else b'RUNPATH' not in dump)
    observe('original',None)
    old = command(selected,'--print-rpath','--set-rpath','/packages/lib','--output','refused','original',ok=False)
    assert old.returncode and not old.stdout and not path('refused').exists()
    for name, program in [('C++',cpp),('Lean',candidate)]:
        args0 = ['--set-rpath','/packages/lib','--output']
        assert command(program,'--print-rpath',*args0,'printed','original').stdout == b'\n'
        assert command(program,*args0,'bare','original').stdout == b''
        assert path('printed').read_bytes() == path('bare').read_bytes()
        observe('bare',b'/packages/lib')
        for query in [cpp,candidate]:
            assert command(query,'--print-rpath','bare').stdout == b'/packages/lib\n'
        print(name,sha256(path('bare').read_bytes()).hexdigest())
    command(candidate,'--set-rpath','/packages/other','--output','changed','bare')
    assert command(cpp,'--print-rpath','changed').stdout == b'/packages/other\n'
    path('guest.ld').write_text('PHDRS { headers PT_PHDR PHDRS; text PT_LOAD FILEHDR PHDRS; }\n'
        'SECTIONS { . = SIZEOF_HEADERS + 0x1000; .text : { *(.text) } :text }\n')
    path('guest.S').write_text('.global _start\n.type _start,%function\n.text\n_start:\n'
        ' adrp x8,_DYNAMIC\n add x8,x8,:lo12:_DYNAMIC\n ldrb w0,[x8]\n mov x8,#93\n svc #0\n'
        '.data\n.global flag_read\n.type flag_read,%object\n.size flag_read,1\nflag_read: .byte 19\n')
    command('cc','-nostdlib','-fPIE','-pie','-Wl,--no-dynamic-linker,-Tguest.ld,--export-dynamic','-o','guest','guest.S')
    for enrolled in [False,True]:
        raw = bytearray(path('guest').read_bytes()); elf = ELF(raw)
        if enrolled:
            dyn = elf.named['.dynamic']
            for s in (x for x in elf.ss if x[1] in (2,11)):
                names = elf.ss[s[6]][4]
                for i in range(s[4],s[4]+s[5],s[9]):
                    j = names+elf.read('I',i)[0]
                    if raw[j:raw.index(0,j)] == b'flag_read':
                        struct.pack_into('<HQ',raw,i+6,elf.ss.index(dyn),dyn[3])
        path('guest.src').write_bytes(raw); path('guest.src').chmod(0o755)
        assert command('./guest.src',ok=False).returncode == 245
        command(candidate,'--set-rpath','start','--output','guest.new','guest.src')
        path('guest.new').chmod(0o755)
        assert command('./guest.new',ok=False).returncode == 245
        assert command(cpp,'--print-rpath','guest.new').stdout == b'start\n'
    print('Both original and edited guests returned 245.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['cpp','selected','candidate']:
        parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--fixture',type=Path)
    with tempfile.TemporaryDirectory(prefix='named-elf-review-') as tmp:
        run(Path(tmp),parser.parse_args())
