"""Audit and run the actual full placed branch, then the existing full rereader."""
import argparse, hashlib, json, os, re, signal, subprocess, time
from pathlib import Path
p = argparse.ArgumentParser(description=__doc__)
for key in ('lake', 'mathlib', 'imports', 'sources', 'input', 'out'):
    p.add_argument('--' + key, required=True, type=Path)
p.add_argument('--sha256', required=True)
p.add_argument('--text', required=True)
a = p.parse_args()
a.out.mkdir(parents=True, exist_ok=False)
root = Path(__file__).resolve().parent
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(a.input) == a.sha256
main = root / 'DirectPlacedMain.lean'
assert sha(main) == '37e3f17a63d660f49473e9026958d66be62a65550d132e083c322ff9000fe615'
observer = a.sources / 'PackagingObservationMain.lean'
assert sha(observer) == 'e6e94108591b958c5b78fc20ef6dd36e1203c7538bfaeade273a83837be615f0'
snapshot = a.out / main.name
snapshot.write_bytes(main.read_bytes())
source = a.out / 'source'
source.write_bytes(a.input.read_bytes())
middle, removed = a.out / 'middle', a.out / 'removed'
env = {k: os.environ[k] for k in ('HOME', 'PATH', 'TMPDIR', 'LEAN_SYSROOT') if k in os.environ}
env['LEAN_PATH'] = str(a.out.resolve()) + ':' + str(a.imports.resolve())
records = []
def run(args, label):
    cmd = [str(a.lake.resolve()), 'env', 'lean', '-DmaxHeartbeats=200000', *map(str, args)]
    start = time.monotonic()
    process = subprocess.Popen(cmd, cwd=a.mathlib, env=env, start_new_session=True,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    timeout = False
    try:
        stdout, stderr = process.communicate(timeout=45)
    except subprocess.TimeoutExpired:
        timeout = True
        os.killpg(process.pid, signal.SIGKILL)
        stdout, stderr = process.communicate()
    record = dict(label=label, command=cmd, exit=process.returncode, timeout=timeout,
                  seconds=time.monotonic()-start, stdout=stdout, stderr=stderr)
    records.append(record)
    (a.out / 'attempt.json').write_text(json.dumps(records, indent=2)+'\n')
    assert process.returncode == 0 and not timeout, record
    return stdout + stderr
log = run(['-R', a.out.resolve(), '-o', a.out.resolve()/'DirectPlacedMain.olean', snapshot.resolve()], 'compile')
assert 'warning:' not in log
audit = a.out / 'Audit.lean'
audit.write_text('import Lean\nimport DirectPlacedMain\nopen Lean Elab Command\nrun_cmd do\n'
    '  let env ← getEnv\n  let some idx := env.getModuleIdx? `DirectPlacedMain | throwError "missing module"\n'
    '  for (decl, _) in env.constants.toList do\n    if env.getModuleIdxFor? decl == some idx then\n'
    '      logInfo m!"OWNED {decl}"\n      elabCommand (← `(#print axioms $(mkIdent decl)))\n')
log = run([audit.resolve()], 'all-owned-axioms')
axioms = {v.strip() for group in re.findall(r'depends on axioms: \[([^]]*)\]', log) for v in group.split(',')}
assert 'warning:' not in log and log.count('OWNED ') == 5
assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}
run(['--run', snapshot.resolve(), source.resolve(), a.text, middle.resolve(), removed.resolve()], 'actual-full-placed-branch')
run(['--run', observer.resolve(), 'compare', source.resolve(), middle.resolve(), removed.resolve(), a.text], 'actual-full-reread')
assert sha(source) == a.sha256 and sha(a.input) == a.sha256
report = dict(input_sha256=a.sha256, request_utf8_hex=a.text.encode().hex(), runs=records,
              outputs={f.name: sha(f) for f in (middle, removed)},
              scope='Fresh five-owned diagnostic only; supplied consistent library build is reused. No ELF execution.')
(a.out / 'report.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report))
