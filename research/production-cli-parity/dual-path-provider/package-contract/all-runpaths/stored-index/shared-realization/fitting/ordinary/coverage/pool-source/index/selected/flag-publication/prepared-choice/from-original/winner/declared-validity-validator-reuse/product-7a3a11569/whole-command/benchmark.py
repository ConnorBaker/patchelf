"""Run matched complete native commands, enforcing each expected observation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import resource
import shutil
import statistics as stats
import subprocess
import tempfile
import time

p=argparse.ArgumentParser()
for flag in ('prior','candidate','cases','report'):p.add_argument('--'+flag,required=True,type=Path)
p.add_argument('--candidate-sha',required=True)
p.add_argument('--cpu',required=True,type=int)
p.add_argument('--pairs',type=int,default=6)
a=p.parse_args()
if a.pairs<2 or a.pairs%2: p.error('use a positive even number of pairs')
paths={'prior':a.prior.resolve(),'candidate':a.candidate.resolve()}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(paths['prior'])=='671540d7e91606f62a24098aa30b87bc8998a64d108d6c86b23e89d2d594d3e3'
assert sha(paths['candidate'])==a.candidate_sha and sha(paths['candidate'])!=sha(paths['prior'])
os.sched_setaffinity(0,{a.cpu})
here=Path(__file__).resolve().parent
known=json.loads((here.parent.parent/'result.json').read_text())['inputSHA']
known.update({'new29':'4fba3212bffd4164c7307fd753ee10e1d8d7eaacb665a1bd6ffeffc7ff3de775',
              'new29.run':'5935d4f62f5cc4520bf0dfb53ea52cbbf23ef3c20fbda32e302c9303a5e1ae87'})
sent=b'destination sentinel\n'
sent_hash=hashlib.sha256(sent).hexdigest()
groups={}
def add(name,argv,status=0,stderr='',stdout='',output=None):
    groups[name]={'argv':argv,'status':status,'stderr':stderr,'stdout':stdout,'output':output}
add('version',['--version'],stdout='patchelf 0.19.3\n')
for n in ('40','43','out40','out43','new29'): add('validate '+n,['validate',n])
add('validate overlap',['validate','overlap'],5,'validate: overlap: output sections overlap each other or the section header table\n')
add('validate new29.run',['validate','new29.run'],5,'validate: new29.run: output bytes failed to parse: Patchelf.Elf.ParseError.dynamicOffsetOutOfBounds\n')
for n,raw in [('40','$ORIGIN/../lib'),('43','$ORIGIN/../lib'),('new29','RIGIN')]:
    for force in [False,True]:
        mode='FORCE' if force else 'normal'; failed=(n=='40' and not force) or (n=='new29' and force)
        err=('patchelf: search-path edit changes an OS-specific program payload\n' if n=='40' else
             'patchelf: dynamic string table index out of bounds\n') if failed else ''
        expected=(sent_hash if failed else known['new29.run'] if n=='new29' else known['out'+n] if force else
                  '19107bf27051433b964ce20e02c477dbd7b07714f75080089742f7ab82ea52aa')
        add(f'{mode} {n}',(['--force-rpath'] if force else [])+['--set-rpath',raw,'--output','destination',n],int(failed),err,output=expected)
used={s for g in groups.values() for s in g['argv'] if s in known}
data={name:[] for name in groups}
with tempfile.TemporaryDirectory(dir=a.report.resolve().parent,prefix='validator-command-cases-') as scratch:
    run=Path(scratch)
    for n in sorted(used):
        shutil.copy2(a.cases/n,run/n)
        assert sha(run/n)==known[n], n
    def once(variant,case):
        g=groups[case];dst=run/'destination'
        if g['output']:
            dst.write_bytes(sent);dst.chmod(0o640);before=dst.stat()
        usage=resource.getrusage(resource.RUSAGE_CHILDREN)
        start=time.perf_counter_ns()
        r=subprocess.run([paths[variant],*g['argv']],cwd=run,capture_output=True)
        elapsed=time.perf_counter_ns()-start
        end=resource.getrusage(resource.RUSAGE_CHILDREN)
        assert (r.returncode,r.stdout,r.stderr)==(g['status'],g['stdout'].encode(),g['stderr'].encode()),(variant,case,r)
        if g['output']:
            assert sha(dst)==g['output'], (variant,case)
            if g['status']:
                after=dst.stat()
                assert (before.st_ino,before.st_mtime_ns,before.st_mode)==(after.st_ino,after.st_mtime_ns,after.st_mode)
            dst.unlink()
        return {'wallNs':elapsed,'childCpuUs':round(1e6*((end.ru_utime-usage.ru_utime)+(end.ru_stime-usage.ru_stime)))}
    for case in groups:
        for variant in paths: once(variant,case)
    rng=random.Random(599)
    for round_ in range(a.pairs):
        cases=list(groups);rng.shuffle(cases)
        for case in cases:
            order=list(paths)
            if (round_ + list(groups).index(case))%2:order.reverse()
            pair={'round':round_,'order':order}
            for variant in order:pair[variant]=once(variant,case)
            data[case].append(pair)
        print(f'finished {round_+1}/{a.pairs}',flush=True)
    assert all(sha(run/n)==known[n] for n in used)
for name, rows in data.items():
    ratios=[r['candidate']['wallNs']/r['prior']['wallNs'] for r in rows]
    g=groups[name]
    g['timeMs']={v:round(stats.median(r[v]['wallNs']/1e6 for r in rows),3) for v in paths}
    g['cpuMs']={v:round(stats.median(r[v]['childCpuUs']/1000 for r in rows),3) for v in paths}
    g['ratioMedian']=round(stats.median(ratios),5)
    g['ratioIQR']=[round(q,5) for q in stats.quantiles(ratios,n=4,method='inclusive')[::2]]
    g['range']=[round(min(ratios),5),round(max(ratios),5)]
    g['faster']=sum(r<1 for r in ratios)
    g['samples']=rows
a.report.write_text(json.dumps({'cpu':a.cpu,'balancedPairs':a.pairs,'sourceHashes':{n:known[n] for n in sorted(used)},
                                'binaries':{v:sha(f) for v,f in paths.items()},'groups':groups},indent=2)+'\n')
for k,g in groups.items(): print(k,g['timeMs'],g['ratioMedian'],g['ratioIQR'],g['faster'])
