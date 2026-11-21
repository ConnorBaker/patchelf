from pathlib import Path
import os,subprocess,json,gzip,hashlib,re
D=Path(__file__).parent;R=Path('/home/connorbaker/Packages/patchelf-lean-rebased');F=D/'local/lean/tests';pin='1c2eaaed891d903c2e49abc16f7f3070f6d2b3c1';ref=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf';h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();old=json.load(gzip.open(D/'suite.json.gz'));fs=subprocess.check_output(['git','-C',R,'ls-tree','-r','--name-only',pin,'lean/tests','tests']).decode().splitlines();bound={}
for f in fs:
 p=D/'local'/f;data=subprocess.check_output(['git','-C',R,'show',pin+':'+f]);assert p.read_bytes()==data,f;bound[f]=hashlib.sha256(data).hexdigest()
env=dict(os.environ,PATCHELF_BIN=str(D/'native'),PATCHELF_REFERENCE=str(ref),PATCHELF_C_BIN=str(ref),PATCHELF_UPSTREAM_2B4B49D=str(ref),PATCHELF_TEST_LS='/nix/store/2gfxiwls9hbgwdwcy43mprchwsq36mg6-coreutils-9.11/bin/ls',PATCHELF_TEST_LS_RUNNER=str(D/'tools/usr/bin/qemu-x86_64-static'))
with (D/'expanded-local.log').open('wb')as f:r=subprocess.run([F/'run.sh'],cwd=F,env=env,stdout=f,stderr=subprocess.STDOUT)
assert r.returncode==0;r=(D/'expanded-local.log').read_text();verdicts=dict(re.findall(r'^\[([^]]+)\]\.\.\. (PASS|FAIL|SKIP)',r,re.M));assert verdicts==dict(old['local'],**{'69-cli-pathless-replace-needed':'PASS'})and len(verdicts)==83
receipt=dict(product='42bfde9a0ee214e415107ce7b4c00a8011b51130',testRevision=pin,native=h(D/'native'),normalBuilds=1,local=verdicts,sourceFiles=bound,exit=0,scope='full83 local rerun with expanded existing case68; official74 and properties remain earlier actual same-binary records; total named157=74+83',priorReceipt='941c6ec6f',fixture=h(F/'fixtures/runpath-needed-filter.elf.gz'))
(D/'expanded-local.json').write_text(json.dumps(receipt,indent=2)+'\n');print('PASS83local82/0/1; expanded case68; bound',len(fs),'test files')
