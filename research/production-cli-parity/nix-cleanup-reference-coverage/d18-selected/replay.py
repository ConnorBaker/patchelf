#!/usr/bin/env python3
"""Fresh small proof replay using explicitly supplied coherent parent imports."""
import argparse,subprocess,pathlib,os,tempfile,hashlib,json
p=argparse.ArgumentParser();p.add_argument('--sdk',required=True);p.add_argument('--product',required=True);p.add_argument('--produced',required=True);p.add_argument('--selected',required=True);p.add_argument('--repo',required=True);a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
origins={'ReferenceCover':'557b3cc4:research/production-cli-parity/nix-cleanup-reference-coverage/ReferenceCover.lean','LiveNameInfix':'352957d4:research/production-cli-parity/nix-live-name-infix/LiveNameInfix.lean','NoteMemoryView':'d75d6b3c:research/production-cli-parity/path-version-needs/installed-source-frame/virtual/source/NoteMemoryView.lean','ProjectedSpellingPool':'d75d6b3c:research/production-cli-parity/path-version-needs/installed-source-frame/virtual/source/ProjectedSpellingPool.lean'}
manifest={r['module']:r for r in json.loads((here/'source-manifest.json').read_text())}
with tempfile.TemporaryDirectory(prefix='cleanup-d18-') as tmp:
 w=pathlib.Path(tmp);prod=pathlib.Path(a.product);env={k:os.environ[k] for k in ['PATH','LC_ALL'] if k in os.environ};env['PATH']=a.sdk+':'+env.get('PATH','');env['LEAN_PATH']=':'.join([str(w),a.produced,a.selected,str(prod/'.lake/build/lib/lean'),str(prod/'.lake/packages/Cli/.lake/build/lib/lean')])
 for m in ['LiveNameInfix','NoteMemoryView','ProjectedSpellingPool','ReferenceCover','SlotReference','ProducedReference']:
  raw=subprocess.check_output(['git','-C',a.repo,'show',origins[m]]) if m in origins else (here/(m+'.lean')).read_bytes()
  assert hashlib.sha256(raw).hexdigest()==manifest[m]['source_sha256'],m
  (w/(m+'.lean')).write_bytes(raw)
  subprocess.run([a.sdk+'/lean','-j1','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],cwd=w,env=env,check=True)
 for m in ['SlotReference','ProducedReference']:subprocess.run([a.sdk+'/leanchecker',m],cwd=w,env=env,check=True)
 print('fresh six research modules and two kernel roots PASS; parent source consistency is supplied separately')
