"""Run the package test suites in a prepared private stage and compare a previous receipt."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, gzip, hashlib, json, os, re, shutil, subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ('stage', 'repo', 'previous'):
    parser.add_argument(name, type=Path)
parser.add_argument('revision')
parser.add_argument('expected_sha')
cfg = parser.parse_args()
stage, repo = cfg.stage.resolve(), cfg.repo.resolve()
prev = json.loads(gzip.decompress(cfg.previous.read_bytes()))
exe = stage/'candidate'

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def read(path):
    return path.read_text(errors='replace')

def run(name, argv, cwd, env):
    with (stage/(name+'.log')).open('wb') as dest:
        proc = subprocess.Popen(argv, cwd=cwd, env=env, stdout=dest, stderr=subprocess.STDOUT)
        print(name, proc.pid, flush=True)
        return proc.wait()

def batch_upstream():
    args = ['python3', stage/'run-parity.py', '--repo', repo, '--src', stage/'up',
            '--build', stage/'build', '--exe', exe,'--output', stage/'out','--suite','combined',
            '--tool-path',str(stage/'tools/completion-tools/prefix/bin')+':/usr/bin:/bin']
    assert run('official', args, stage, os.environ) == 0
    return run('invalid', [stage/'up/tests/invalid-elf.sh'], stage/'build/tests',
               dict(os.environ, srcdir=str(stage/'up/tests'), top_srcdir=str(stage/'up')))

def batch_local():
    ref = str(stage/'reference')
    env = dict(os.environ,PATCHELF_BIN=str(exe),PATCHELF_C_BIN=ref,PATCHELF_REFERENCE=ref,
               PATCHELF_UPSTREAM_2B4B49D=ref,PATCHELF_TEST_LS='/nix/store/2gfxiwls9hbgwdwcy43mprchwsq36mg6-coreutils-9.11/bin/ls',
               PATCHELF_TEST_LS_RUNNER=str(stage/'tools/usr/bin/qemu-x86_64-static'))
    tests = stage/'local/lean/tests'
    code = run('local', ['sh', tests/'run.sh'], tests, env)
    extra = {}
    for name in ['revised60', 'augmented61']:
        target = tests/'cases/supplementary-replay.sh'
        shutil.copyfile(stage/name, target)
        rc = run(name, ['sh','-e',target], tests, env)
        extra[name] = dict(exit=rc,log=read(stage/(name+'.log')),sha=sha(stage/name))
        target.unlink()
    return code, extra

def deltas(now, then):
    assert set(now)==set(then)
    return {k: [then[k], v] for k,v in now.items() if v!=then[k]}

assert sha(exe) == cfg.expected_sha
assert sha(stage/'reference') == prev['reference']
assert sha(stage/'run-parity.py') == prev['runner']
assert sha(stage/'up/tests/invalid-elf.sh') == prev['literalScriptSHA']
tests = stage/'local/lean/tests'
local_sources = {p.name:sha(p) for p in (tests/'cases').glob('*.sh')}
assert local_sources == prev['localScripts']
with ThreadPoolExecutor(max_workers=2) as pool:
    upstream = pool.submit(batch_upstream)
    local = pool.submit(batch_local)
    invalid_rc = upstream.result()
    local_rc, supplement = local.result()
manifest = json.loads((stage/'out/results.json').read_bytes())
previous_manifest = prev['official']
assert manifest['tools'] == previous_manifest['tools']
assert [(x['name'],x['script_sha256']) for x in manifest['cases']] == [(x['name'],x['script_sha256']) for x in previous_manifest['cases']]
official = {x['name']:x['exit'] for x in manifest['cases']}
official['invalid-elf'] = invalid_rc
local = dict(re.findall(r'^\[([^]]+)\]\.\.\. (PASS|FAIL|SKIP)',read(stage/'local.log'),re.M))
assert len(official)==74 and len(local)==81
fixtures = manifest['initial_fixture_sha256']
elf = [k for k in sorted(fixtures) if (stage/'build/tests'/k).read_bytes()[:4] == b'\x7fELF']
changed = deltas(fixtures,previous_manifest['initial_fixture_sha256'])
hello = sha(tests/'scratch/fixtures/hello')
receipt = dict(source=cfg.revision,native=cfg.expected_sha,previous=prev['source'],previousNative=prev['native'],
               previousReceiptSHA=sha(cfg.previous),reference=prev['reference'],runner=prev['runner'],official=manifest,
               upstream=prev['upstream'],officialStatus=official,officialDelta=deltas(official,prev['officialStatus']),
               rawOfficialLogs={f.name:read(f) for f in (stage/'out').glob('*.log')},literalInvalid=read(stage/'invalid.log'),
               literalScriptSHA=prev['literalScriptSHA'],local=local,localSource=prev['localSource'],localScripts=local_sources,
               localTranscript=read(stage/'local.log'),localHarnessExit=local_rc,localDelta=deltas(local,prev['local']),
               localLogs={f.name:read(f) for f in (tests/'scratch').glob('*.log')},
               compiledHelloSHA=hello,helloMatchesPredecessor=(hello==prev['compiledHelloSHA']),
               supplementary=supplement,ELF=elf,fixtureDelta=changed,
               property=read(stage/'out/property-rewrite.log').splitlines()[-1])
assert all(supplement[k]['sha']==prev['supplementary'][k]['sha'] for k in supplement)
(stage/'results.json.gz').write_bytes(gzip.compress((json.dumps(receipt,sort_keys=True,indent=2)+'\n').encode(),mtime=0))
print('differences',receipt['officialDelta'],receipt['localDelta'],flush=True)
