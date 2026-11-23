"""Compare the native one-window research implementation, selected command and upstream."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
oracle = runpy.run_path(str(here.parent / 'replay.py'))
aliases = runpy.run_path(str(here.parents[1] / 'page-alias/replay.py'))
reference = oracle['comparators']
Elf = oracle['Elf']
interp, path = oracle['INTERP'], oracle['PATH']
original = (here.parents[5] / 'tests/no-rpath-prebuild/no-rpath-i386').read_bytes()
long_path = b'/foo:' + b'x' * 3702


def run(*arguments):
    return subprocess.run(arguments, capture_output=True, env={'LC_ALL':'C'})


def write(file, data):
    file.write_bytes(data)
    file.chmod(0o755)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def active_relocation():
    data = bytearray(original)
    def word(offset):
        return struct.unpack_from('<I', data, offset)[0]
    phoff = word(28)
    programs = [phoff + 32 * i for i in range(struct.unpack_from('<H', data, 44)[0])]
    lead = next(i for i in programs if word(i) == 1 and word(i+4) == 0)
    interp_row = next(i for i in programs if word(i) == 3)
    dynamic = next(i for i in programs if word(i) == 2)
    base = word(lead+8)
    struct.pack_into('<I', data, lead+24, word(lead+24) | 2)
    rows = data[word(dynamic+4):word(dynamic+4)+word(dynamic+16)]
    rel = next(value for tag,value in struct.iter_unpack('<2I',rows) if tag == 17) - base
    assert word(rel+4) % 256 == 6
    struct.pack_into('<I', data, rel, base+interp_row+16)
    # The entry follows e_phoff to the active PT_INTERP and returns p_filesz after GLOB_DAT.
    code = b'\x8b\x1d' + struct.pack('<I',base+28) + b'\x8b\x9b' + struct.pack('<I',base+interp_row-phoff+16) + b'\xb8\x01\0\0\0\xcd\x80'
    start = word(24)-base
    data[start:start+len(code)] = code
    return data


def replay(args, work):
    root = work/'guest'
    (root/'lib').mkdir(parents=True)
    (root/'foo').mkdir()
    for name in ['ld-linux.so.2',interp.decode().split('/')[-1]]:
        shutil.copy2(args.loader,root/'lib'/name)
    shutil.copy2(args.libc,root/'foo/libc.so.6')
    source, dest = work/'input', work/'output'

    def execute(file, extra=False):
        env = ['-E','LD_LIBRARY_PATH=/foo'] if extra else []
        return run(args.qemu,'-L',root,*env,file)

    def edit(editor, name, prints=()):
        write(dest,b'sentinel')
        return run(editor,'--page-size','4096',*prints,'--set-interpreter',interp,'--set-rpath',name,
                   '--output',dest,source)

    parity = oracle['watch'](original,False)
    write(source,parity)
    result = {}
    for key,editor in [('upstream',args.upstream),('selected',args.selected),('joint',args.candidate)]:
        result[key] = {}
        for phase,opts in [('bare',[]),('printed',['--print-interpreter'])]:
            issued = edit(editor,long_path,opts)
            assert issued.returncode == 0 and issued.stderr == b''
            data = dest.read_bytes()
            result[key][phase] = dict(bytes=len(data),sha256=digest(data),
                count=struct.unpack_from('<H',data,44)[0],guest_exit=execute(dest).returncode,
                stdout=issued.stdout.decode())
    assert result == json.loads((here/'print-parity.json').read_bytes())

    cases = [
        ('official', original, path), ('whole',reference['source_variant'](original,'whole'),path),
        ('live',reference['source_variant'](original,'overlap'),path), ('stored',original,b'libc.so.6'),
        ('suffix',original,b'bc.so.6'), ('fresh',original,b'x'*9), ('cross',original,long_path),
        ('next',original,long_path+b'Y'), ('causal',original,b'/'+b'x'*3702+b':/foo'),
        ('page',oracle['watch'](original,True),b'/foo:'+b'x'*3740), ('unregistered-bit',parity,long_path),
    ]
    for label,offset in [('low',0x804901c),('middle',0x804901d),('high',0x804901e)]:
        cases.append((label,aliases['source'](original,offset,True),path))
    expected = [json.loads(line) for line in (here/'cases.jsonl').read_text().splitlines()]
    actual = []
    for label,data,name in cases:
        write(source,data)
        row = {'case':label}
        for key,editor in [('before',args.selected),('candidate',args.candidate)]:
            issued = edit(editor,name)
            assert issued.stdout == b''
            if issued.returncode:
                assert dest.read_bytes() == b'sentinel'
                row[key] = issued.stderr.decode().strip()
                continue
            raw = dest.read_bytes()
            assert Elf(raw).interp() == interp and Elf(raw).strings()[1] == [(29,name.decode()),(1,'libc.so.6')]
            assert run(editor,'--print-interpreter','--print-rpath','--print-needed',dest).stdout == interp+b'\n'+name+b'\nlibc.so.6\n'
            guest = execute(dest, not name.startswith(b'/foo:') and label != 'causal')
            row[key] = dict(size=len(raw),num=struct.unpack_from('<H',raw,44)[0],sha=digest(raw),guest=guest.returncode)
            if label == 'causal':
                assert raw.count(name+b'\0') == 1
                last = raw.index(name+b'\0') + len(name)-1
                row[key]['last_required_provider_byte'] = last
                write(dest,raw[:last]+b'p'+raw[last+1:])
                lost = execute(dest)
                assert lost.returncode == 127 and b'libc.so.6' in lost.stderr
        actual.append(row)
    assert actual == expected
    write(source,active_relocation())
    assert digest(source.read_bytes()) == 'de2cbec52c0bc820bd0d97ae6c788d3011989c6995c3aa653217a2a38aa412b0'
    assert execute(source,True).returncode == 0
    for editor in [args.selected,args.candidate]:
        issued = edit(editor,path)
        assert issued.returncode == 1 and dest.read_bytes() == b'sentinel'
        assert issued.stderr == b'patchelf: no private LOAD-backed interpreter range\n'
    print('Print interaction, 14 selected/candidate comparisons, final provider byte and live GLOB_DAT passed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for name in ['candidate','selected','upstream','qemu','loader','libc']:
        parser.add_argument(name,type=Path)
    with tempfile.TemporaryDirectory(prefix='one-window-lean-') as stage:
        replay(parser.parse_args(),Path(stage))
