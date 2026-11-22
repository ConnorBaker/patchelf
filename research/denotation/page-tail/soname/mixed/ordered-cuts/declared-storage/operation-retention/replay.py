"""Replay three ordinary package edits on the identical GNU-built ELF."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import runpy
import struct
import subprocess as sp
import sys
import tarfile
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
widths = runpy.run_path(str(ROOT / 'normal-native-d11194a45/suite/width.py'))
tail = runpy.run_path(str(ROOT / 'tail-only.py'))
requested = tail['REQUEST']
upstream_sha = '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
digest = tail['digest']
opcodes = ['--set-rpath', '--set-soname', '--add-needed']
probe = """import ctypes,sys
l=ctypes.CDLL(sys.argv[1])
print(bytes((ctypes.c_ubyte*int(sys.argv[2])).in_dll(l,'_start')).hex())
print(ctypes.c_ubyte.in_dll(l,'sampled').value)
try: print(ctypes.c_int.in_dll(l,'package_observation').value)
except ValueError: print('absent')
"""

def reads(data, info):
    # The test corpus has one SHT_DYNAMIC, one PT_DYNAMIC, and a uniquely file-backed pool.
    ph, sh = struct.unpack_from('<QQ',data,32)
    ps,pn,ss,sn = struct.unpack_from('<4H',data,54)
    sections = [struct.unpack_from('<IIQQQQIIQQ',data,sh+i*ss) for i in range(sn)]
    segments = [struct.unpack_from('<IIQQQQQQ',data,ph+i*ps) for i in range(pn)]
    dynamic, = [s for s in sections if s[1]==6]
    addr, = [value for tag,value in info['programRows'] if tag==5]
    size, = [value for tag,value in info['programRows'] if tag==10]
    runtime, = [p[2]+addr-p[3] for p in segments if p[0]==1 and p[3]<=addr and addr+size<=p[3]+p[5]]
    linked = sections[dynamic[6]]
    def strings(rows,offset,size):
        return [[tag,data[offset+i:data.index(0,offset+i,offset+size)].decode()] for tag,i in rows
                if tag in (1,14,15,29)]
    return dict(linked=strings(info['sectionRows'],linked[4],linked[5]),
                program=strings(info['programRows'],runtime,size))

def run(work, native, upstream):
    with tarfile.open(ROOT.parents[1] / 'fixtures.tar.gz') as archive:
        base = bytearray(archive.extractfile('base').read())
    assert digest(base) == '0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
    home = work / 'pkg'
    (home / 'bin').mkdir(parents=True)
    (home / 'lib').mkdir()
    provider = home / 'lib' / 'long-directory-name'
    sp.run(['cc','-shared','-fPIC','-nostdlib','-Wl,--build-id=none','-x','c','-','-o',provider],
           input=b'int package_observation = 917;',check=True)
    def call(argv):
        p = sp.run(argv,capture_output=True,timeout=10)
        def render(b): return b.decode(errors='replace').replace(str(work),'$WORK')
        return dict(code=p.returncode,out=render(p.stdout),err=render(p.stderr))
    def observe(f, width):
        data = f.read_bytes()
        r = widths['table'](data)
        r['names'] = reads(data,r)
        physical = r.pop('declared')
        r['declared'] = physical if r['fits'] else None
        r['translatedFileSlice'] = physical
        for k in ['rawAfterNull','sectionRows','programRows']: r.pop(k)
        r['metadata'] = {s:call([native,'--print-'+s,f]) for s in ['soname','needed','rpath']}
        r['validate'] = call([native,'validate',f])
        r['exec'] = call([f])
        r['dso'] = call([sys.executable,'-IS','-c',probe,f,str(width)])
        return r
    results = []
    for start, width in [(159,1),(160,1),(176,17),(239,1)]:
        b = bytearray(base)
        b[268] = 17
        struct.pack_into('<HQQ',b,270,8,0x400198+start,width)
        for j in range(max(start,160), min(240,start+width)):
            b[0x198+j] = (j % 31) + 128
        f = home / 'bin' / 'src'
        f.write_bytes(b)
        f.chmod(0o755)
        orig = observe(f,width)
        assert orig['dso']['out'].splitlines() == [orig['declared'],'0','absent']
        assert orig['exec']['code']==53 and orig['validate']['code']==0
        row = {'start':start,'width':width,'original':orig,'edits':{}}
        for label, editor in [('d111',native),('upstream',upstream)]:
            for op in opcodes:
                out = f.with_name('out')
                out.write_bytes(b'sentinel')
                out.chmod(0o755)
                rec = {'command':call([editor,op,requested,'--output',out,f])}
                if rec['command']['code']==0:
                    rec['file'] = observe(out,width)
                    if op == '--add-needed':
                        spare = work/'spare'
                        provider.rename(spare)
                        try: rec['missingProvider'] = call([sys.executable,'-IS','-c',probe,out,str(width)])
                        finally: spare.rename(provider)
                else: assert out.read_bytes()==b'sentinel'
                assert f.read_bytes()==b
                row['edits'][label+op] = rec
        for key, rec in row['edits'].items():
            if (target := rec.get('file')) is None:
                assert key == 'd111--set-soname' and start >= 160
                assert rec['command']['code']==1 and 'changed section symbol' in rec['command']['err']
                continue
            assert target['validate']['code']==0
            names = target['names']
            op = key.split('--')[1]
            goal = {'set-rpath':[[14,'libsample.so'],[29,requested]],
                    'set-soname':[[14,requested],[15,'/original/long']],
                    'add-needed':[[1,requested],[14,'libsample.so'],[15,'/original/long']]}[op]
            assert names['linked']==names['program']==goal
            assert target['dso']['code']==0
            obj, sample, dep = target['dso']['out'].splitlines()
            assert sample=='0'
            if op == 'add-needed':
                assert dep=='917' and rec['missingProvider']['code']!=0
                assert 'cannot open shared object file' in rec['missingProvider']['err']
                wanted = ('00' if key.startswith('d111') else '5a')*width
                assert obj==wanted and target['exec']['code']==(0 if key.startswith('d111') else 53)
            else:
                assert obj==orig['declared']==target['declared']
                assert target['exec']['code']==53 and dep=='absent'
        results.append(row)
    return results

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('upstream',type=Path)
    args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    assert digest(args.upstream.read_bytes())==upstream_sha
    with tempfile.TemporaryDirectory(prefix='declared-storage-edits-') as tmp:
        work=Path(tmp)
        native=work/'native'
        with native.open('wb') as f:
            sp.run(['zstd','-qdc',args.archive],stdout=f,check=True)
        assert digest(native.read_bytes())==tail['NATIVE']['candidate']
        native.chmod(0o700)
        print(json.dumps({'d111':digest(native.read_bytes()),'upstream':upstream_sha,
                          'operand':requested,'cases':run(work,native,args.upstream)},indent=2))
