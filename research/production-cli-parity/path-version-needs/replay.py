#!/usr/bin/env python3
"""Replay actual per-role checks with an explicitly supplied coherent Lean build.
Cases JSON: [{"label":..., "source":..., "target":..., "operand":...,
              "expected_accept":true, "source_sha256":..., "target_sha256":...}].
Relative fixture paths resolve against the cases file. No product build is performed.
"""
import argparse, hashlib, json, os, pathlib, signal, subprocess, time
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean',required=True);p.add_argument('--imports',required=True)
p.add_argument('--cli-imports',required=True);p.add_argument('--cases',required=True)
p.add_argument('--out',required=True);p.add_argument('--timeout',type=int,default=180)
a=p.parse_args();casefile=pathlib.Path(a.cases).resolve();out=pathlib.Path(a.out);out.mkdir(parents=True,exist_ok=True)
env={k:os.environ[k] for k in ('PATH','LC_ALL') if k in os.environ}
env['LEAN_PATH']=str(pathlib.Path(a.imports).resolve())+':'+str(pathlib.Path(a.cli_imports).resolve())
records=[]
for c in json.loads(casefile.read_text()):
    paths={k:(casefile.parent/pathlib.Path(c[k])).resolve() for k in ('source','target','operand')}
    hashes={k+'_sha256':hashlib.sha256(v.read_bytes()).hexdigest() for k,v in paths.items()}
    for k,v in hashes.items():
        if k in c and c[k]!=v: raise RuntimeError('fixture digest mismatch: '+c['label']+' '+k)
    cmd=[a.lean,'-j1','-DwarningAsError=true','--run',str(pathlib.Path(__file__).with_name('Probe.lean')),*map(str,paths.values())]
    start=time.monotonic();proc=subprocess.Popen(cmd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
    try: stdout,stderr=proc.communicate(timeout=a.timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid,signal.SIGKILL);proc.communicate();raise
    rec={**c,**hashes,'exit':proc.returncode,'stdout':stdout,'stderr':stderr,'elapsed_seconds':time.monotonic()-start}
    records.append(rec);(out/'report.json').write_text(json.dumps(records,indent=2)+'\n')
    if proc.returncode or ('check=ok' in stdout)!=c['expected_accept']:raise RuntimeError('unexpected result: '+c['label'])
print('PASS',len(records),'actual per-role checks')
