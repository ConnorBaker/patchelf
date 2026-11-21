"""Probe the actual fitting file action and two published editors on a suffix-merged ELF."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0,str(HERE.parents[2]/'independent-readers'))
from fixture import generate, sections

def digest(data):
    return hashlib.sha256(data).hexdigest()

def run(sdk, upper, lower, selected, upstream, d, guard):
    env = os.environ | {'PATH': str(sdk)+':'+os.environ['PATH'], 'LEAN_PATH': f'{upper}:{lower}'}
    lean = [sdk/'lean','--run']
    def fitting(source,wanted,out):
        return sp.run([*lean,upper/'FitFile.lean',source,wanted,out],env=env,capture_output=True)
    def symbol(file):
        return sp.check_output([sys.executable,'-c',
            'import ctypes,sys; f=getattr(ctypes.CDLL(sys.argv[1]),"PKG_SUFFIX",None); print(f() if f else "absent")',file],
            text=True).strip()
    (d/'exported.c').write_text('int PKG_SUFFIX(void) { return 37; }\n')
    original = d/'exported.so'
    sp.run(['cc','-shared','-nostdlib','-fPIC','-Wl,--build-id=none','-Wl,--hash-style=both',
            '-Wl,-rpath,XPKG_SUFFIX','exported.c','-o',original],cwd=d,check=True)
    src = original.read_bytes()
    sh = sections(src)
    dynsym, names = sh['.dynsym'][2], sh['.dynstr'][2]
    index, = struct.unpack_from('<I',src,dynsym[4]+dynsym[9])
    name = names[4]+index
    assert index == 2 and src[name-1:name+11] == b'XPKG_SUFFIX\0'
    report = {'symbol':{}}
    for label,tool in [('original',None),('fit',None),('selected',selected),('upstream',upstream)]:
        out = original if label=='original' else d/label
        if label=='fit':
            fitting(original,'Z',out).check_returncode()
        elif tool:
            sp.run([tool,'--force-rpath','--set-rpath','Z','--output',out,original],check=True)
        dynamic = sp.check_output(['readelf','-dW',out],text=True)
        assert ('(RUNPATH)' in dynamic and '[XPKG_SUFFIX]' in dynamic) if label=='original' else ('(RPATH)' in dynamic and '[Z]' in dynamic)
        observable = symbol(out)
        assert observable == ('absent' if label=='fit' else '37')
        report['symbol'][label] = [digest(out.read_bytes()),observable]
    if guard:
        guarded,guard_lower = guard
        genv = env | {'LEAN_PATH': f'{guarded}:{guard_lower}'}
        guarded_driver = [*lean,guarded/'GuardedFile.lean']
        after = d/'guarded-result'
        after.write_bytes(b'sentinel')
        refused = sp.run([*guarded_driver,original,'Z',after],env=genv,capture_output=True)
        assert refused.returncode==1 and after.read_bytes()==b'sentinel'
        broken = d/'truncated.so'
        header = sh['.dynsym'][1]
        assert dynsym[5] == 2*dynsym[9] and struct.unpack_from('<I',src,sh['.hash'][2][4]+4)[0]==2
        cut = bytearray(src)
        struct.pack_into('<Q',cut,header+32,dynsym[9])
        broken.write_bytes(cut)
        assert symbol(broken)=='37'
        guarded_ok = sp.run([*guarded_driver,broken,'Z',after],env=genv,capture_output=True)
        old_guard = '622a279ba2c3e9e5774b9edc81f27be743fcc8fec5a91abb6984fe705395b394'
        new_guard = 'c873c0ba23f8f11bcfdecdba370f2bde038f34eb7c409da78f9861bbadd334e3'
        revision = digest((guarded/'Guarded.lean').read_bytes())
        assert revision in [old_guard,new_guard]
        if revision==old_guard:
            guarded_ok.check_returncode()
            assert symbol(after)=='absent'
        else:
            assert guarded_ok.returncode==1 and after.read_bytes()==b'sentinel'
            assert b'runtime symbol demand exceeds declared table' in guarded_ok.stderr
        raw = d/'truncated-raw'
        fitting(broken,'Z',raw).check_returncode()
        cpp = d/'truncated-cpp'
        sp.run([upstream,'--force-rpath','--set-rpath','Z','--output',cpp,broken],check=True)
        assert raw.read_bytes()==cpp.read_bytes() and symbol(raw)=='absent'
        if revision==old_guard:
            assert raw.read_bytes()==after.read_bytes()
        before = d/'truncated-selected'
        before.write_bytes(b'sentinel')
        native = sp.run([selected,'--force-rpath','--set-rpath','Z','--output',before,broken],capture_output=True)
        assert native.returncode==1 and before.read_bytes()==b'sentinel'
        report['truncated'] = {'original':digest(cut),'guard-on-full':refused.stderr.decode().strip(),
            'guard-on-truncated':guarded_ok.stderr.decode().strip() or 'admitted',
            'guard-source':revision, 'raw-upstream':digest(raw.read_bytes()),'selected':native.stderr.decode().strip(),
            'source-export':symbol(broken),'raw-target-export':symbol(raw)}
    for wanted,result in [('Z','conflicting original byte permission'),('YPKG_SUFFIX','ok true')]:
        got = sp.check_output([*lean,HERE/'Keep.lean',original,wanted,str(name),'11'],env=env,text=True).strip()
        assert got==result
    tag,_ = generate(d)
    same = bytearray((d/'client.so').read_bytes())
    sh = sections(same)
    dy, names = sh['.dynamic'][2], sh['.dynstr'][2]
    i, = struct.unpack_from('<Q',same,tag+8)
    start = names[4]+i
    n, = [p for p in range(dy[4],dy[4]+dy[5],16) if struct.unpack_from('<Q',same,p)[0]==1]
    struct.pack_into('<Q',same,n+8,i+4)
    assert same[start:start+8]==b'$ORIGIN\0'
    split = bytearray((d/'control').read_bytes())
    terminal = sections(split)['.linked_names'][2][4]+i+4
    terminated = bytearray(split)
    terminated[terminal] = 0
    report['windows'] = []
    for data,wanted,ok in [(same,'abcdGIN',True),(same,'abcdGAI',False),(split,'$ORI',False),(terminated,'$ORI',True)]:
        file = d/'window'
        out = d/'window.out'
        file.write_bytes(data)
        out.write_bytes(b'sentinel')
        p = fitting(file,wanted,out)
        expected = bytearray(data) if ok else bytearray(b'sentinel')
        if ok:
            struct.pack_into('<Q',expected,tag,15)
            expected[start:start+7] = b'X'*7
            expected[start:start+len(wanted)+1] = wanted.encode()+b'\0'
        assert p.returncode == (0 if ok else 1) and out.read_bytes() == expected
        report['windows'].append([wanted,p.returncode,p.stderr.decode().strip(),digest(out.read_bytes())])
    return report

if __name__=='__main__':
    sdk,upper,lower,selected,upstream,*guard = map(lambda x:Path(x).resolve(),sys.argv[1:])
    assert digest(upstream.read_bytes()) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        if selected.suffix == '.zst':
            binary = d/'selected-editor'
            with binary.open('wb') as f:
                sp.run(['zstd','-dc',selected],stdout=f,check=True)
            binary.chmod(0o700)
            selected = binary
        assert digest(selected.read_bytes()) == '24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
        print(json.dumps(run(sdk,upper,lower,selected,upstream,d,guard),indent=2))
