"""Compare live and file readers on an ordinary GNU-linked non-PIE GNU/Linux package."""
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess

HERE = Path(__file__).resolve().parent
RUNPATH = "$ORIGIN/lib"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(argv, cwd, *, overrides=None, check=True):
    env = {k:v for k,v in os.environ.items() if not k.startswith("LD_")}
    return subprocess.run(argv, cwd=cwd, env=env | (overrides or {}), check=check, capture_output=True, text=True)


def header(data):
    assert data[:6] == b'\x7fELF\x02\x01'
    phoff, = struct.unpack_from('<Q', data, 32)
    size, count = struct.unpack_from('<HH', data, 54)
    return [(phoff+i*size, struct.unpack_from('<II6Q', data, phoff+i*size)) for i in range(count)]


def order_loads(src):
    data = bytearray(src.read_bytes())
    loads = [(off,p) for off,p in header(data) if p[0] == 1]
    for (off,_),(_,row) in zip(loads,sorted(loads,key=lambda e:e[1][3])):
        struct.pack_into("<II6Q",data,off,*row)
    src.write_bytes(data)


def observe(src):
    symbols = subprocess.check_output(["nm","-an",src],text=True).splitlines()
    addr, = [int(line.split()[0],16) for line in symbols if line.endswith(" d anchor")]
    records = header(src.read_bytes())
    (row, load), = [(i,p) for i,(_,p) in enumerate(records) if p[0] == 1 and p[3] <= addr < p[3]+p[6]]
    dynamic, = [p for _,p in records if p[0] == 2]
    loads = [p[3] for _,p in records if p[0] == 1]
    return dict(row=row,file=load[2], va=load[3], pa=load[4], dynamic=dynamic[3],
                load_vas_ascending=loads == sorted(loads))


def compare(work, binaries, spare=0, no_sort=False, linker=()):
    original = work/'original'
    original.mkdir()
    lib = original/'lib'
    lib.mkdir()
    (work/'lib.c').write_text('int provider(void) { return 73; }\n')
    run(['cc','-shared','-fPIC','-Wl,-soname,libphysical.so','lib.c','-o',lib/'libphysical.so'],work)
    shutil.copyfile(HERE/'client.c',work/'client.c')
    src = original/'client'
    run(['cc','-g0','-O0','-fno-pie','-no-pie','-fuse-ld=bfd',f'-Wl,--spare-dynamic-tags={spare}',
         *linker,'client.c','-L'+str(lib),'-lphysical','-o',src],work)
    data = src.read_bytes()
    probe = run([src,'raw','0'],work,overrides={'LD_LIBRARY_PATH':str(lib)},check=False)
    index, va, pa, number = map(int,probe.stdout.split())
    assert pa == va and number == 73
    pos = header(data)[index][0]+24
    edited = work/'staging'
    results = {}
    variants = [('affine',pa),('zero',0)] if spare or linker else [('affine',pa),('nonaffine',pa+7),
        ('zero',0),('one',1),('below',415),('boundary',416),('above',417)]
    for suffix, physical in variants:
        prepared = bytearray(data)
        struct.pack_into('<Q',prepared,pos,physical)
        src.write_bytes(prepared)
        reads = {'raw':str(physical),'delta':str((physical-va) % 2**64)}
        def guest(path, flags):
            result = {}
            for mode,value in reads.items():
                completed = run([path,mode,value],work,overrides=flags,check=False)
                assert not completed.stderr, completed
                idx,v,p,provider = map(int,completed.stdout.split())
                observation = observe(path)
                assert idx == observation['row'] and observation['va'] == v and observation['pa'] == p and provider == 73
                result[mode] = completed.returncode
            return result
        missing = run([src,'raw',reads['raw']],work,check=False)
        assert missing.returncode == 127 and 'libphysical.so' in missing.stderr
        old = guest(src,{'LD_LIBRARY_PATH':str(lib)})
        assert old == {'raw':0,'delta':0}
        result = {'source':sha(src),'input':observe(src),'original_process':old}
        outputs = {}
        for name,binary in binaries.items():
            edited.mkdir()
            shutil.copytree(lib,edited/'lib')
            order = ['--no-sort'] if no_sort else []
            outcome = run([binary,*order,'--set-rpath',RUNPATH,'--output',edited/'client',src],work,check=False)
            moved = work/'relocated'
            edited.rename(moved)
            if outcome.returncode:
                assert not (moved/'client').exists(), outcome
                record = {'error':outcome.stderr.strip(),'exit':outcome.returncode}
            else:
                dst = moved/'client'
                dst.chmod(0o755)
                printed = run([binary,'--print-rpath',dst],work).stdout.rstrip('\n')
                assert printed == RUNPATH
                vals = guest(dst,{})
                before, file = observe(dst), sha(dst)
                outputs[name] = dst.read_bytes()
                local = moved/'lib/libphysical.so'
                local.unlink()
                withdrawn = run([dst,'raw',reads['raw']],work,check=False)
                assert withdrawn.returncode == 127 and 'libphysical.so' in withdrawn.stderr
                shutil.copyfile(lib/'libphysical.so',local)
                control = None
                if name == "upstream" and not before["load_vas_ascending"]:
                    order_loads(dst)
                    control = dict(sha256=sha(dst),reads=observe(dst),guest=guest(dst,{}))
                    assert control["reads"]["load_vas_ascending"] and control["guest"] == old
                    assert run([binary,'--print-rpath',dst],work).stdout == RUNPATH+"\n"
                record = dict(sha256=file,reads=before,guest=vals,
                              printed=printed,provider_withdrawn=withdrawn.returncode)
                if control is not None:
                    record["order_loads_by_va"] = control
            shutil.rmtree(moved)
            result[name] = record
        if "selected" in outputs and "candidate" in outputs:
            a,b = outputs["selected"],outputs["candidate"]
            assert len(a) == len(b)
            diffs = [i for i,(x,y) in enumerate(zip(a,b)) if x != y]
            assert all(pos <= i < pos+8 for i in diffs)
            result["changed_word_bytes"] = [i-pos for i in diffs]
        assert result["input"]["load_vas_ascending"]
        if not linker and "candidate" in result:
            assert result["candidate"]["reads"]["load_vas_ascending"]
            assert result["candidate"]["guest"] == {"raw":0,"delta":0 if spare else 1}
            if spare:
                assert result["selected"]["sha256"] == result["candidate"]["sha256"]
            elif physical < 416:
                assert result["selected"]["exit"] == 1
            else:
                assert result["selected"]["guest"] == {"raw":1,"delta":0}
        if "upstream" in result:
            assert result["upstream"]["guest"] == old
            if not linker:
                assert result["upstream"]["reads"]["load_vas_ascending"] == (not no_sort and physical >= va)
        results[suffix] = result
    return results
