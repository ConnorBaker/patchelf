"""Run the actual single-vacancy CLI and the unchanged full enrolled rereader."""
import argparse, hashlib, json, os, signal, subprocess, time
from pathlib import Path
p = argparse.ArgumentParser(description=__doc__)
for key in ('lake', 'mathlib', 'main', 'observer', 'input', 'out'):
    p.add_argument('--'+key, required=True, type=Path)
p.add_argument('--imports', required=True, help='Coherent project import directories separated by os.pathsep')
p.add_argument('--sha256', required=True)
p.add_argument('--text', required=True)
p.add_argument('--expect', choices=('accept', 'refuse'), default='accept')
a = p.parse_args()
a.out.mkdir(parents=True, exist_ok=False)
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(a.input) == a.sha256
assert sha(a.main) == '806a27a6f072b253ffc90889f145944e4bef9e4523a2932c6865be8933d3b275'
assert sha(a.observer) == 'e6e94108591b958c5b78fc20ef6dd36e1203c7538bfaeade273a83837be615f0'
source, middle, removed = (a.out / name for name in ('source', 'middle', 'removed'))
source.write_bytes(a.input.read_bytes())
sentinel = b'publication follows both successful certified operations\n'
middle.write_bytes(sentinel)
removed.write_bytes(sentinel)
env = {k: os.environ[k] for k in ('HOME', 'PATH', 'TMPDIR', 'LEAN_SYSROOT') if k in os.environ}
env['LEAN_PATH'] = os.pathsep.join(str(Path(s).resolve()) for s in a.imports.split(os.pathsep))
records = []
def run(main, args):
    cmd = [str(a.lake.resolve()), 'env', 'lean', '-DmaxHeartbeats=200000', '--run', str(main.resolve()), *map(str, args)]
    start = time.monotonic()
    child = subprocess.Popen(cmd, cwd=a.mathlib, env=env, start_new_session=True,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    timeout = False
    try:
        stdout, stderr = child.communicate(timeout=45)
    except subprocess.TimeoutExpired:
        timeout = True
        os.killpg(child.pid, signal.SIGKILL)
        stdout, stderr = child.communicate()
    result = dict(command=cmd, exit=child.returncode, timeout=timeout,
                  seconds=time.monotonic()-start, stdout=stdout, stderr=stderr)
    records.append(result)
    (a.out / 'attempt.json').write_text(json.dumps(records, indent=2)+'\n')
    return child.returncode == 0 and not timeout
accepted = run(a.main, [source.resolve(), a.text, middle.resolve(), removed.resolve()])
retained = run(a.observer, ['compare', source.resolve(), middle.resolve(), removed.resolve(), a.text]) if accepted else None
immutable = sha(source) == sha(a.input) == a.sha256
sentinels = middle.read_bytes() == removed.read_bytes() == sentinel
good = immutable and accepted == (a.expect == 'accept') and (retained if accepted else sentinels)
report = dict(passed=good, input_sha256=a.sha256, request_utf8_hex=a.text.encode().hex(),
              source_immutable=immutable, runs=records,
              outputs={f.name: sha(f) for f in (middle, removed)},
              refusal_sentinels_unchanged=sentinels if not accepted else None,
              scope='Finite actual interpreter calls on a supplied coherent verified library; no library rebuild or target ELF execution.')
(a.out / 'report.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report))
assert good, report
