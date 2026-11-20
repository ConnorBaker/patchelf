from pathlib import Path
import subprocess,os,json,hashlib
w=Path(__file__).parent;parent=Path('/tmp/patchelf-production-parent-independent-uqwbe2k_');prod=parent/'source/lean';old=Path('/tmp/patchelf-production-source-adversarial-4pmdfcy8');out=w/'owner-controls';out.mkdir(exist_ok=False);env={k:os.environ[k] for k in ['PATH','HOME','LANG','LC_ALL','TMPDIR'] if k in os.environ};env['LEAN_PATH']=':'.join(map(str,[w/'imports',prod/'.lake/build/lib/lean',prod/'.lake/packages/Cli/.lake/build/lib/lean']));lean='/tmp/patchelf-lean-toolchains/lean-4.29.1-linux_aarch64/bin/lean';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();cases=[]
for name in ['true','apt']:
 for mutant in [False,True]:
  p=old/(name+'-owned-pool.elf') if mutant else Path('/usr/bin')/name;h=sha(p)
  for mode in ['admit','transport']:
   cmd=[lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','--run',str(w/'sources/OwnersMain.lean'),mode,str(p)];r=subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=120);assert sha(p)==h;row={'fixture':str(p),'source_sha256':h,'mutant':mutant,'mode':mode,'command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr};assert (r.returncode==0)==(mode=='transport' or not mutant),row
   if mutant and mode=='admit':assert 'source symbol table is partial or refers to moved pool' in r.stderr
   cases.append(row)
(out/'report.json').write_text(json.dumps({'status':'pass','scope':'Actual source owner-scanner/profile discriminator; no whole-public applicability or ELF/loader-validity claim for mutated symbol0.','cases':cases},indent=2)+'\n');print(out/'report.json')
