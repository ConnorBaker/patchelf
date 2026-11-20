"""Run the unchanged pinned version reproducers with each production compiler binary."""
import argparse, hashlib, json, os, subprocess, sys
from pathlib import Path
p = argparse.ArgumentParser()
for key in ('baseline', 'candidate', 'qemu', 'sysroot', 'world', 'cases', 'out'):
    p.add_argument('--'+key, type=Path, required=True)
a = p.parse_args()
a.out.mkdir(exist_ok=False)
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
assert sha(a.baseline) == '06db2ba6d9c5b17206b9e7e4585e4a57a1d422330e58d60d17e2dae77f2ed88f'
results = {}
for label, tool in [('429', a.baseline), ('436', a.candidate)]:
    results[label] = {}
    for name, script in [('exports', a.cases/'replay.py'), ('definitions', a.cases/'definition.py'),
                         ('requirements', a.cases.parent/'loaded-version-need.py')]:
        argv = [os.fsencode(script), os.fsencode(tool), os.fsencode(a.qemu), os.fsencode(a.sysroot)]
        if name == 'requirements':
            argv = [os.fsencode(script), os.fsencode(a.world), os.fsencode(tool), os.fsencode(tool),
                    os.fsencode(a.qemu), os.fsencode(a.sysroot)]
        run = subprocess.run([os.fsencode(sys.executable), *argv], capture_output=True, timeout=120,
                             env={'PATH': os.defpath, 'LC_ALL':'C'})
        (a.out/(label+'-'+name+'.stdout')).write_bytes(run.stdout)
        (a.out/(label+'-'+name+'.stderr')).write_bytes(run.stderr)
        assert run.returncode == 0, (label, name, run.returncode)
        results[label][name] = json.loads(run.stdout)
        if name != 'requirements': results[label][name].pop('editor')
        else:
            for part in ('candidate', 'upstream'): results[label][name][part].pop('editor')
assert results['429'] == results['436'], 'cross-compiler version observation/output difference'
report = {'baseline': sha(a.baseline), 'candidate': sha(a.candidate), 'cases': 9,
          'exact_equal': True, 'results': results['436']}
(a.out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({'cases':9, 'exact_equal':True}))
