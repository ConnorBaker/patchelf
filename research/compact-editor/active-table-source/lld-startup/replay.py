"""Reproduce the exact public failure and compare two candidate placements on its package."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tarfile

from geometry import PAGES, directory, reserve, structure

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
SHA = '2b4b49d36b62690860414dd127f567be4f1f3208'
LLD = '/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin'
FIXED = {'PATH':'/usr/bin:/bin:'+LLD, 'LC_ALL':'C'}
LEAN = REPO/'editor/.lake/build/bin/patchelf'
REQUEST = '/lib/'+'r'*200


def run(*args, cwd=None, env=FIXED, check=True):
    return subprocess.run(args, env=env, cwd=cwd, check=check, capture_output=True)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def versions(file):
    tags = run('readelf','-dW',file).stdout
    sections = run('readelf','-SW',file).stdout
    addr = int(re.search(rb'\(VERDEF\)\s+(0x[0-9a-f]+)',tags)[1],16)
    section = int(re.search(rb'\]\s+\.gnu\.version_d\s+\w+\s+([0-9a-f]+)',sections)[1],16)
    assert addr == section
    return addr


def checks(source, tmp):
    src = source.read_bytes()
    _, _, _, _, _, dyn, _, _, _, relro, rows = structure(src)
    original_debug, = (dyn[3]+i*16+8 for i,(tag,_) in enumerate(rows) if tag==21)
    original_init = dict(rows)[25]
    def read(p):
        env = FIXED | {'LD_PRELOAD':str(tmp/'live.so'), 'ORIGINAL_DEBUG_SLOT':str(original_debug),
                       'ORIGINAL_INIT_SLOT':str(original_init)}
        r = run(p, env=env)
        assert r.stdout == b'42'
        values = dict((k,int(v)) for k,v in re.findall(r'([a-z_]+)=(\d+)',r.stderr.decode()))
        assert values['live'] == 1 and values['value'] == 42
        ph, _, ps, _ = directory(p.read_bytes())
        pHdr, = (h for _, h in ps if h[0] == 6)
        assert values['phdr'] == pHdr[3] and pHdr[2] == ph
        assert values['rows'] == len(ps)
        return values | {'version':versions(p),'path':run(LEAN,'--print-rpath',p).stdout.decode().rstrip('\n')}
    receipt = {'selected_sha':sha(LEAN),'upstream':SHA,'source_sha':sha(source),'original':read(source),
               'original_slots':{'debug':original_debug,'init':original_init}}
    assert receipt['selected_sha'] == '291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa'
    original_pages = {q:[relro[3]//q*q,(relro[3]+relro[6])//q*q] for q in PAGES}
    receipt['effective_relro'] = original_pages
    receipt['cases'] = {}
    candidates = {'selected':(LEAN,src),'upstream':(tmp/'upstream',src),
                  'copied_dynamic':(LEAN,reserve(src,False)),'shifted_arrays':(LEAN,reserve(src,True))}
    for case,(tool,data) in candidates.items():
        inp = tmp/(case+'.exe')
        inp.write_bytes(data)
        inp.chmod(0o755)
        prior = read(inp)
        dest = tmp/'out'
        imgs = []
        for printed in (False,True):
            dest.write_bytes(b'untouched')
            args = ['--print-rpath'] if printed else []
            result = run(tool,*args,'--set-rpath',REQUEST,'--output',dest,inp,check=False)
            assert result.stdout == (b'\n' if printed else b'')
            state = {'status':result.returncode,'diagnostic':result.stderr.decode().strip()}
            if result.returncode:
                assert case=='selected' and b'no suitable startup DYNAMIC mapping' in result.stderr
                assert dest.read_bytes()==b'untouched'
            else:
                assert not result.stderr
                dest.chmod(0o755)
                reading = read(dest)
                assert reading['path']==REQUEST
                state.update(sha=sha(dest),reading=reading)
            imgs.append(state)
        assert imgs[0]==imgs[1]
        receipt['cases'][case] = {'prepared':prior,'actual':imgs[0]}
    before=receipt['original']
    lo = receipt['cases']['copied_dynamic']['actual']['reading']
    hi = receipt['cases']['shifted_arrays']['actual']['reading']
    assert (before['same_debug'],lo['same_debug'],hi['same_debug'])==(1,0,1)
    assert (before['same_init'],lo['same_init'],hi['same_init'])==(1,1,0)
    assert lo['debug'] != original_debug == hi['debug']
    assert lo['version']==before['version']==hi['version'] and lo['writable']==hi['writable']==0
    return receipt


def lean_resources(tmp):
    revision = '392703b1941fe471ac03553830d08214620cf00a'
    sdk = Path(os.environ.get('LEAN_SDK_BIN',
        '/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin'))
    env = os.environ | {'PATH':str(sdk)+':'+os.environ['PATH']}
    assert '4.36.0-rc2' in run('lean','--version',env=env).stdout.decode()
    subtree = tmp/'frozen'
    subtree.mkdir()
    archive = run('git','-C',REPO,'archive',revision,'editor').stdout
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(subtree,filter='data')
    proofs = subtree/'editor/proofs'
    battery = proofs/'.lake/packages/batteries'
    battery.parent.mkdir(parents=True)
    run('git','clone','-q','--shared',REPO/'editor/proofs/.lake/packages/batteries',battery)
    pin = json.loads((proofs/'lake-manifest.json').read_text())['packages'][0]['rev']
    run('git','-C',battery,'checkout','-q','--detach',pin)
    run('lake','build','+Editor.Dynamic','+Batteries.Tactic.OpenPrivate',cwd=proofs,env=env)
    observed = run('lake','env','lean','-DwarningAsError=true','--run',HERE/'Reads.lean',
                   tmp/'vexe',tmp/'norelro',cwd=proofs,env=env).stdout.decode()
    lines = ' '.join(observed.split())
    common = 'Except.error "no unowned affine program table on the header LOAD page"'
    assert lines == ' '.join(f'Except.ok ([4096, 8192, 16384, 32768, 65536], {writable}, false, false, {common})'
                              for writable in ('false','true'))
    return {'source':revision,'batteries':pin,'results':observed.splitlines()}


def main(tmp):
    script=run('git','-C',REPO,'show',SHA+':tests/verdef-relocate.sh').stdout.decode()
    for f,c in re.findall(r'''cat > "\$\{SCRATCH\}/([^"]+)" <<'EOF'\n(.*?)\nEOF''',script,re.S):
        (tmp/f).write_text(c+'\n')
    run('cc','-O0','-no-pie','-fno-pie','-fuse-ld=lld','-rdynamic','-Wl,--version-script=vexe.map','-o','vexe','vexe.c',cwd=tmp)
    run('cc','-Wall','-Wextra','-Werror','-fPIC','-shared','-o',tmp/'live.so',HERE/'live.c','-ldl')
    for name in ['elf.h','patchelf.h','patchelf.cc']:
        (tmp/name).write_bytes(run('git','-C',REPO,'show',SHA+':src/'+name).stdout)
    run('c++','-std=c++17','-O1','patchelf.cc','-o','upstream',cwd=tmp)
    receipt = checks(tmp/'vexe',tmp)
    # Run the unmodified upstream test with a two-stage witness as its SET adapter.
    test = tmp/'verdef-relocate.sh'
    test.write_text(script)
    test.chmod(0o755)
    adapter = tmp/'case-editor'
    adapter.write_text("#!/usr/bin/python3\nimport sys\nsys.dont_write_bytecode = True\n" +
                       "sys.path.insert(0," + repr(str(HERE)) + ")\nfrom replay import case_editor\ncase_editor()\n")
    adapter.chmod(0o755)
    receipt['script_witnesses'] = {}
    for mode in ('copied_dynamic','shifted_arrays'):
        trial = run(test,cwd=tmp,env=FIXED|{'PATCHELF':str(adapter),'CASE_LAYOUT':mode},check=False)
        assert trial.returncode == 77 and b"linker 'lld': .gnu.version_d not relocated" in trial.stdout
        receipt['script_witnesses'][mode] = {'status':trial.returncode,'stdout':trial.stdout.decode().splitlines()}
    run('cc','-O0','-no-pie','-fno-pie','-fuse-ld=lld','-rdynamic','-Wl,--version-script=vexe.map','-Wl,-z,norelro','-o','norelro','vexe.c',cwd=tmp)
    witness=run(LEAN,'--set-rpath',REQUEST,tmp/'norelro',check=False)
    assert witness.returncode==1 and run(tmp/'norelro').stdout==b'42'
    receipt['norelro_control']=witness.stderr.decode().strip()
    receipt['source_resources'] = lean_resources(tmp)
    return receipt


def case_editor():
    import sys
    argv = sys.argv[1:]
    assert len(argv) == 3 and argv[:2] == ['--set-rpath',REQUEST]
    status = run(LEAN,*argv,check=False)
    if status.returncode == 0:
        return
    assert b'no suitable startup DYNAMIC mapping' in status.stderr
    file = Path(argv[-1])
    assert file.name == 'vexe-lld'
    data = reserve(file.read_bytes(),os.environ['CASE_LAYOUT']=='shifted_arrays')
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)/'prepared'
        p.write_bytes(data)
        run(LEAN,*argv[:2],p)
        file.write_bytes(p.read_bytes())


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-lld-replay-') as tmp:
        print(json.dumps(main(Path(tmp)),indent=2,sort_keys=True))
