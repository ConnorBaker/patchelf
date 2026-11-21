from pathlib import Path
import concurrent.futures,gzip,hashlib,json,os,re,subprocess,sys
D,R=map(lambda x:Path(x).resolve(),sys.argv[1:3]); U=D/'up'; B=U.resolve().parent/'build'; E=D/'product/lean/.lake/build/bin/patchelf'; F=D/'local/lean/tests'
baseline=json.load(gzip.open(D/'parent/reference158.json.gz'))
ref=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(k,args,env,cwd):
 with (D/(k+'.log')).open('wb') as f:return subprocess.run(args,env=env,cwd=cwd,stdout=f,stderr=subprocess.STDOUT).returncode
assert h(ref)=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
assert h(D/'run-parity.py')=='f95db89d195f71f86d67cfd898ca35fc0006c902c77e54bab65101f75956cc6d'
assert baseline['fixtures']=={p.name:h(p) for p in (B/'tests').iterdir() if p.is_file()}
assert baseline['localScripts']=={p.name:h(p) for p in (F/'cases').glob('*.sh') if p.name!='71-cli-edit-needed-anchor.sh'}
with concurrent.futures.ThreadPoolExecutor(2) as ex:
 off=ex.submit(run,'official',['python3',D/'run-parity.py','--repo',R,'--src',U,'--build',B,'--exe',E,'--output',D/'out','--suite','combined','--tool-path',str(D/'tools/completion-tools/prefix/bin')+':/usr/bin:/bin'],os.environ,D)
 ref=str(ref);loc=ex.submit(run,'local',[F/'run.sh'],dict(os.environ,PATCHELF_BIN=str(E),PATCHELF_REFERENCE=ref,PATCHELF_C_BIN=ref,PATCHELF_UPSTREAM_2B4B49D=ref,PATCHELF_TEST_LS='/nix/store/2gfxiwls9hbgwdwcy43mprchwsq36mg6-coreutils-9.11/bin/ls',PATCHELF_TEST_LS_RUNNER=str(D/'tools/usr/bin/qemu-x86_64-static')),F)
 off=off.result();loc=loc.result()
inv=run('invalid',[U/'tests/invalid-elf.sh'],dict(os.environ,srcdir=str(U/'tests'),top_srcdir=str(U)),B/'tests')
m=json.loads((D/'out/results.json').read_bytes());o={r['name']:r['exit'] for r in m['cases']};o['invalid-elf']=inv
local=dict(re.findall(r'^\[([^]]+)\]\.\.\. (PASS|FAIL|SKIP)',(D/'local.log').read_text(),re.M))
cur=dict(official=o,local=local,fixtures=m['initial_fixture_sha256'],tools=m['tools'],localScripts={p.name:h(p) for p in (F/'cases').glob('*.sh')},officialScripts={r['name']:r['script_sha256'] for r in m['cases']},invalid=h(U/'tests/invalid-elf.sh'),literalInvalid=(D/'invalid.log').read_text(),localHello=h(F/'scratch/fixtures/hello'),property=(D/'out/property-rewrite.log').read_text().splitlines()[-1],officialSkipLogs={k:(D/'out'/(k+'.log')).read_text() for k,v in o.items() if v==77},localSkipLogs={k:(F/'scratch'/(k+'.log')).read_text() for k,v in local.items() if v=='SKIP'})
parent=json.load(gzip.open(D/'parent/reference158.json.gz'));same={k:({n:x for n,x in v.items() if n not in ['71-cli-edit-needed-anchor','71-cli-edit-needed-anchor.sh']} if k in ['local','localScripts'] else v)==baseline[k] for k,v in cur.items()}
receipt=dict(previous158={n:x for n,x in local.items() if n!='71-cli-edit-needed-anchor'}==baseline['local'] and o==baseline['official'],new71=local.get('71-cli-edit-needed-anchor')=='PASS', product=sys.argv[3],baseline='c5b5a9143c1ee13596fdb48b09936602520f6df8',baselineNative=parent['native'],priorReceipt='8d5c7d8d9',native=h(E),harness=[off,loc,inv],same=same,**cur)
(D/'suite.json.gz').write_bytes(gzip.compress(json.dumps(receipt,sort_keys=True,indent=2).encode(),mtime=0));print(same,len(o),len(local),off,loc,inv)
