from pathlib import Path
import hashlib,gzip,json,os,re,subprocess,concurrent.futures,collections,sys
W=Path(__file__).resolve().parent;Z=W/'suite';repo=Path('/home/connorbaker/Packages/patchelf');base=Path('/tmp/patchelf-production-suite-mo5suxcq');H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=json.load(gzip.open(repo.parent/'patchelf-lean-rebased/research/production-cli-parity/nix-occupied-version-slot/whole-6e384fd4/results.json.gz')); b=json.loads((W/'bindings.json').read_text());exe=W/'frozen';assert H(exe)==b['native'];(Z/'candidate').symlink_to(exe)
p=subprocess.Popen(['git','-C',repo,'archive',b['source'],'tests','lean/tests'],stdout=subprocess.PIPE);subprocess.run(['tar','x','-C',Z/'local'],stdin=p.stdout,check=True);assert p.wait()==0
tmp=(Z/'local/lean/tests/cases/60-class-path-placement.sh')
env=dict(os.environ,PATCHELF_BIN=str(exe),PATCHELF_C_BIN=str(Z/'reference'),PATCHELF_REFERENCE=str(Z/'reference'),PATCHELF_UPSTREAM_2B4B49D=str(Z/'reference'),PATCHELF_TEST_LS='/nix/store/2gfxiwls9hbgwdwcy43mprchwsq36mg6-coreutils-9.11/bin/ls',PATCHELF_TEST_LS_RUNNER=str(base/'usr/bin/qemu-x86_64-static'))
up='2b4b49d36b62690860414dd127f567be4f1f3208';assert (Z/'up/tests/invalid-elf.sh').read_bytes()==subprocess.check_output(['git','-C',repo,'show',up+':tests/invalid-elf.sh'])
def run(name,args,e,cwd):
 with (Z/(name+'.log')).open('wb') as f:
  p=subprocess.Popen(args,env=e,cwd=cwd,stdout=f,stderr=subprocess.STDOUT);print(name,p.pid,flush=True);return p.wait()
with concurrent.futures.ThreadPoolExecutor(3)as ex:
 jobs={name:ex.submit(run,name,cmd,env_,cwd) for name,cmd,env_,cwd in [
 ('official',['python3',Z/'run-parity.py','--repo',repo,'--src',Z/'up','--build',Z/'build','--exe',exe,'--output',Z/'official','--suite','combined','--tool-path',str(base/'completion-tools/prefix/bin')+':/usr/bin:/bin'],os.environ,Z),
 ('local',['sh',Z/'local/lean/tests/run.sh'],env,Z),
 ('invalid',[Z/'up/tests/invalid-elf.sh'],dict(os.environ,srcdir=str(Z/'up/tests'),top_srcdir=str(Z/'up')),Z/'invalid/tests')]}
 result={k:f.result()for k,f in jobs.items()}
raw=json.loads((Z/'official/results.json').read_text());o={r['name']:r['exit'] for r in raw['cases']};o['invalid-elf']=result['invalid'];assert len(o)==74
def names(text):return dict(re.findall(r'^\[([^]]+)\]\.\.\. (PASS|FAIL|SKIP)',text,re.M))
local=names((Z/'local.log').read_text());assert len(local)==81
prior={r['name']:r['exit'] for r in old['official/results.json']['cases']};prior['invalid-elf']=int(old['invalid.rc']);oldlocal=names(old['local.log'])
assert set(local)==set(oldlocal) and set(o)==set(prior)
assert raw['initial_fixture_sha256']==old['official/results.json']['initial_fixture_sha256']
assert {r['name']:r['script_sha256']for r in raw['cases']}=={r['name']:r['script_sha256']for r in old['official/results.json']['cases']}
scr=Z/'local/lean/tests/scratch';logs={k:(scr/(k+'.log')).read_text(errors='replace') for k,v in local.items()if v!='PASS' and (scr/(k+'.log')).exists()}
newscript=subprocess.check_output(['git','-C',repo,'show','608d6f6dfcf3549ed7ead9c847b8867c65ab319f:lean/tests/cases/60-class-path-placement.sh'])
rev=tmp.with_name('revised-case-60.sh');rev.write_bytes(newscript);assert H(rev)=='67b169bd1d03a48f2113e5a0c4081f5612126127f4e54523c4172e1809b94e88'
result['revised60']=run('revised60',['sh','-e',rev],env,Z/'local/lean/tests')
receipt=dict(source=b['source'],binary=b['native'],baseline=old['receipt.json']['source'],upstream=up,reference=H(Z/'reference'),originalScriptStatuses=dict(official=o,local=local),harnessExit=result,officialSkipped={k:(Z/'official'/(k+'.log')).read_text(errors='replace') for k,v in o.items() if v==77},localDiagnostics=logs,property=(Z/'official/property-rewrite.log').read_text(errors='replace').splitlines()[-1],scriptDeltas={k:[prior[k],o[k]] for k in o if prior[k]!=o[k]},localDeltas={k:[oldlocal[k],local[k]]for k in local if oldlocal[k]!=local[k]},officialCounts=dict(collections.Counter(o.values())),localCounts=dict(collections.Counter(local.values())),revised60SHA=H(rev),toolIdentity=raw['tools'],fixtureFiles=raw['initial_fixture_sha256'])
(Z/'receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n');print(receipt['officialCounts'],receipt['localCounts'],receipt['scriptDeltas'],receipt['localDeltas'],flush=True)
