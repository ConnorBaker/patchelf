import argparse
import hashlib
import json
import struct
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
for key in ('out', 'packages', 'guest', 'arm-client', 's390x-client', 'cpp', 'prior', 'lean'):
    p.add_argument('--' + key, required=True, type=Path)
p.add_argument('--editor',type=Path,help='Optional native candidate built from these exact sources')
a = p.parse_args()
a.out.mkdir(parents=True, exist_ok=False)

def run(args):
    c = subprocess.run(args, capture_output=True)
    return [c.returncode, c.stdout.decode(errors='replace'), c.stderr.decode(errors='replace')]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

records = []
path, name = '$ORIGIN/providers', 'libnix-probe.so'
operand = a.out / 'operand'
operand.write_bytes(b'libz-p.so.1\0' + path.encode() + b'\0' + name.encode())
for arch, triple, loader, qemu, client in [
    ('armhf','arm-linux-gnueabihf','ld-linux-armhf.so.3','qemu-arm-static',a.arm_client),
    ('s390x','s390x-linux-gnu','ld64.so.1','qemu-s390x-static',a.s390x_client)]:
    base = a.packages / arch / 'usr/lib' / triple / 'libz.so.1.3.1'
    glibc = a.guest / arch / 'usr/lib' / triple
    for label, maker in [('cpp',a.cpp), ('prior',a.prior)]:
        d = a.out / (arch + '-' + label)
        d.mkdir()
        src, dest = d / 'source', d / 'libz.so.1'
        assert run([maker,'--set-soname','@'+str(operand),'--output',src,base])[0] == 0
        source_sha = sha(src)
        argv = ['--force-rpath','--set-rpath',path,'--add-needed',name,'--output']
        historical = run([a.prior,*argv,d/'previous',src])
        upstream = run([a.cpp,*argv,d/'upstream',src])
        assert upstream[0] == 0
        check = run([a.lean,'--run',Path(__file__).with_name('Witness.lean'),src,dest,'force'])
        assert check[0] == 0, check
        opposite = d / 'other-order'
        reversed_flags = run([a.lean,'--run',Path(__file__).with_name('Run.lean'),'--add-needed',name,'--set-rpath',path,'--force-rpath','--print-needed','--output',opposite,src])
        assert reversed_flags[0] == 0 and name not in reversed_flags[1] and 'libc.so.6' in reversed_flags[1] and sha(opposite) == sha(dest), reversed_flags
        default = d/'default'
        default_check = run([a.lean,'--run',Path(__file__).with_name('Witness.lean'),src,default,'default'])
        assert default_check[0] == 0 and 'RUNPATH' in run(['readelf','-d',default])[1],default_check
        native = {}
        if a.editor:
            for force, reference in [(True,dest),(False,default)]:
                target = d/('native-force' if force else 'native-default')
                cmd = [a.editor] + (['--force-rpath'] if force else []) + ['--add-needed',name,'--set-rpath',path,'--output',target,src]
                native[str(force)] = run(cmd)
                assert native[str(force)][0] == 0 and sha(target) == sha(reference),native
        fields = run(['readelf' ,'--dynamic','--wide',dest])[1]
        assert f'[{path}]' in fields and f'[{name}]' in fields and 'RPATH' in fields
        negative = []
        control = Path(__file__).with_name('Qualifier.lean')
        for original, request in [(base,path),(src,path+'s'),(dest,path)]:
            checked = run([a.lean,'--run',control,original,request,name])
            assert checked[0] == 1,checked
            negative.append(checked[1].strip())
        b = bytearray(src.read_bytes())
        wide, endian = b[4] == 2, '<' if b[5] == 1 else '>'
        word = 'Q' if wide else 'I'
        get = lambda fmt, pos: struct.unpack_from(endian + fmt,b,pos)[0]
        ph = get(word,32 if wide else 28)
        stride = get('H',54 if wide else 42)
        count = get('H',56 if wide else 44)
        dynamic = next(off for off in range(ph,ph+stride*count,stride) if get('I',off) == 2)
        table = get(word,dynamic+(8 if wide else 4))
        size = 8 if wide else 4
        while get(word,table) != 0:
            table += size*2
        residual = table+5*size
        assert get(word,residual) == 0
        struct.pack_into(endian+word,b,residual,1)
        tight = d/'one-changed-residual';tight.write_bytes(b)
        shortage = run([a.lean,'--run',control,tight,path,name])
        assert shortage[0] == 1 and 'spare' in shortage[1],shortage
        negative.append(shortage[1].strip())
        providers = d / 'providers' 
        providers.mkdir()
        alias = providers / name
        alias.symlink_to(glibc/'libm.so.6')
        cmd = [a.guest/'usr/bin'/qemu,glibc/loader,'--inhibit-cache','--library-path',str(d)+':'+str(glibc),client]
        if arch == 'armhf':
            cmd += [dest,'libz-p.so.1']
        yes = run(cmd)
        alias.unlink()
        no = run(cmd)
        assert yes[0] == 0 and no[0] != 0 and (no[0] == 21 if arch == 'armhf' else name in (no[1]+no[2])), (yes,no)
        assert sha(src) == source_sha and len(src.read_bytes()) == len(dest.read_bytes())
        records.append(dict(abi=arch,preparer=label,package=sha(base),source=source_sha,emitted=sha(dest),
                            bytes=src.stat().st_size,qualifier=check,default_mode=sha(default),native=native,negatives=negative,opposite=sha(opposite),pre_add_print=reversed_flags[1],old=historical,upstream=upstream,guest=yes,withheld=no))
(a.out/'results.json').write_text(json.dumps(records,indent=2)+'\n')
