import gzip,hashlib,json,subprocess,sys
from pathlib import Path
d,r=map(Path,sys.argv[1:])
new='60987fd70b92c8b59350922a57599df0f5f4f59d:research/production-cli-parity/dual-path-provider/role-action/optional/selected.json.gz'
old='11818edcc:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/bindings.json.gz'
read=lambda s:json.loads(gzip.decompress(subprocess.check_output(['git','-C',r,'show',s])))
j=read(new);baseline=read(old);build=json.load(gzip.open(d/'bindings.json.gz'));lib=d/'product/lean'
assert len(j)==len(baseline)==210
main=set(build['setups']['Patchelf.Main']['imports'])|{'Patchelf.Main'}
same={}
for n in sorted(set(j)&set(build['roots'])):
 s=(lib/('.lake/packages/Cli'if n.startswith('Cli.')else '')/(n.replace('.','/')+'.lean')).read_bytes()
 actual=hashlib.sha256(s).hexdigest();assert j[n]['source']==actual
 same[n]=[actual,j[n]['artifact']==build['roots'][n]]
assert main<=set(same)
(d/'proof-overlap.json').write_text(json.dumps({'currentProof':new,'priorProof':old,'nodes':len(j),'main':len(main),'sourceMatches':same,'changedSources':sorted(n for n in same if baseline[n]['source']!=j[n]['source'])},sort_keys=True,indent=2))
print(len(same),sum(v[1]for v in same.values()))
