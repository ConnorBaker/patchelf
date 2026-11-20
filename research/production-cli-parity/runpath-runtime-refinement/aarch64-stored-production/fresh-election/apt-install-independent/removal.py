#!/usr/bin/env python3
"""Loader-only corroboration of separately certified pure removal files."""
import argparse,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['controls','provider','loader','out']:p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();a=argparse.Namespace(**{k:v.resolve() for k,v in vars(a).items()});a.out.mkdir(parents=True,exist_ok=False);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();rows=[]
for i,root in enumerate([a.out/'first',Path(tempfile.mkdtemp(prefix='apt-removed-unrelated-'))]):
 (root/'bin').mkdir(parents=True,exist_ok=True);(root/'lib').mkdir(exist_ok=True);shutil.copy2(a.provider,root/'lib/libapt-private.so.0.0')
 for case in ['ordinary','renamed']:
  for stage in ['input','removed']:
   src=a.controls/(case+'.'+stage);before=sha(src);dst=root/'bin'/(case+'.'+stage);shutil.copy2(src,dst)
   env=os.environ.copy()
   for n in ['LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT']:env.pop(n,None)
   q=subprocess.run([str(a.loader),'--list',str(dst)],env=env,capture_output=True,timeout=30)
   text=q.stdout.decode();assert q.returncode==0,(case,stage,q.stderr)
   line=next(x for x in text.splitlines() if 'libapt-private.so.0.0 =>' in x);resolved=Path(line.split('=>',1)[1].strip().split()[0]).resolve()
   assert (resolved==(root/'lib/libapt-private.so.0.0').resolve())==(stage=='input')
   assert sha(src)==sha(dst)==before
   label=f'prefix{i}-{case}-{stage}';(a.out/(label+'.stdout')).write_bytes(q.stdout);(a.out/(label+'.stderr')).write_bytes(q.stderr)
   rows.append({'prefix':str(root),'case':case,'stage':stage,'input_sha256':before,'exit':q.returncode,'provider':str(resolved)})
(a.out/'report.json').write_text(json.dumps({'scope':'loader checks on separately certified pure removal outputs; not normal production removal flag','controls_report_sha256':sha(a.controls/'report.json'),'provider_sha256':sha(a.provider),'loader_sha256':sha(a.loader),'rows':rows,'source_files_unchanged':True},indent=2)+'\n');print('PASS',len(rows))
