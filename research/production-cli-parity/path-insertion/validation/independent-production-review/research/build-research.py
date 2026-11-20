from pathlib import Path
import json,hashlib,subprocess,os,sys,tempfile,datetime,re
w=Path(__file__).parent;parent=Path('/tmp/patchelf-production-parent-independent-uqwbe2k_');prod=parent/'source/lean';lean=Path('/tmp/patchelf-lean-toolchains/lean-4.29.1-linux_aarch64/bin/lean');selection=json.load(open(w/'source-selection.json'));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();env={k:os.environ[k] for k in ['PATH','HOME','LANG','LC_ALL','TMPDIR'] if k in os.environ};env['LEAN_PATH']=':'.join(map(str,[w/'imports',prod/'.lake/build/lib/lean',prod/'.lake/packages/Cli/.lake/build/lib/lean']));driver=[str(lean),'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000'];done=json.load(open(w/'built.json')) if (w/'built.json').exists() else {};active=set()
def build(name):
 if name in done:
  assert sha(Path(done[name]['source']))==done[name]['source_sha256'];return
 assert name not in active,('cycle',name);active.add(name);s=selection['modules'][name];src=Path(s['source']);assert sha(src)==s['sha256'];imports=[]
 for line in src.read_text().splitlines():
  if line.startswith('import '):imports.extend(line[7:].split('--')[0].split())
 for dep in imports:
  if dep.split('.')[0] not in ['Patchelf','Cli','Lean','Init','Std']:build(dep)
 rd=Path(tempfile.mkdtemp(prefix=name+'-',dir=w/'records'));args=driver+['-o',str(w/'imports'/f'{name}.olean'),str(src)];available={str(q):sha(q) for root in [w/'imports',prod/'.lake/build/lib/lean',prod/'.lake/packages/Cli/.lake/build/lib/lean'] for q in root.rglob('*') if q.is_file() and ('.olean' in q.name or q.suffix=='.ir')};d=subprocess.run(driver+['--deps',str(src)],env=env,capture_output=True,text=True);(rd/'deps.log').write_text(d.stdout+d.stderr);assert d.returncode==0,(name,d.stderr);actual={str(Path(x).resolve()):sha(Path(x)) for x in d.stdout.splitlines() if Path(x).is_file()};r={'module':name,'source':str(src),'source_sha256':sha(src),'actual_dependencies':actual,'available_artifacts':available,'imports':imports,'environment_allowlist':env,'command':args,'started':datetime.datetime.now(datetime.timezone.utc).isoformat()};(rd/'record.json').write_text(json.dumps(r,indent=2)+'\n');p=subprocess.run(args,cwd=w/'sources',env=env,capture_output=True,text=True);(rd/'stdout.log').write_text(p.stdout);(rd/'stderr.log').write_text(p.stderr);r.update(exit=p.returncode,warning_free='warning:' not in p.stdout+p.stderr,finished=datetime.datetime.now(datetime.timezone.utc).isoformat());(rd/'record.json').write_text(json.dumps(r,indent=2)+'\n');print(name,p.returncode,flush=True)
 if p.returncode or not r['warning_free']:print(p.stdout+p.stderr,flush=True);raise SystemExit(1)
 r['artifacts']={str(q):sha(q) for q in (w/'imports').glob(name+'.olean*')};r['record']=str(rd/'record.json');done[name]=r;(w/'built.json').write_text(json.dumps(done,indent=2)+'\n');active.remove(name)
for name in sys.argv[1:]:build(name)
print('PASS',len(done),flush=True)
