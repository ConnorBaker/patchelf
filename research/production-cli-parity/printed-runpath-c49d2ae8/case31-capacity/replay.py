"""Check exact parent facets, compile the conditional bound, reopen preserved case31."""
import argparse,gzip,hashlib,json,os,pathlib,subprocess
p=argparse.ArgumentParser()
for n in ['lean','imports','cli-imports','out']:p.add_argument('--'+n,required=True)
a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;out=pathlib.Path(a.out).resolve();out.mkdir(parents=True,exist_ok=False);sha=lambda b:hashlib.sha256(b).hexdigest()
ledger=json.loads(gzip.decompress((here/'source-artifacts.json.gz').read_bytes()))
for n,r in ledger['modules'].items():assert sha((pathlib.Path(a.imports)/pathlib.Path(n.replace('.','/')).with_suffix('.olean')).read_bytes())==r['olean_sha256'],n
src=gzip.decompress((here.parent/'case31/app.gz').read_bytes());assert sha(src)=='3613a05ebc5faf569896446f319d1b0cbbf7af0b29472e3769d6063fe5de65a5';(out/'source').write_bytes(src)
text=json.loads((here.parent/'case31/observed.json').read_text())['operand'].encode();assert len(text)==239 and 0 not in text;(out/'operand').write_bytes(text)
env={k:os.environ[k] for k in ['PATH','LC_ALL'] if k in os.environ};env['LEAN_PATH']=a.imports+':'+a.cli_imports;records=[]
for args in [['-o',str(out/'Capacity.olean'),str(here/'Capacity.lean')],['--run',str(here/'Check.lean'),str(out/'source'),str(out/'operand')]]:
 r=subprocess.run([a.lean,'-j1','-DwarningAsError=true',*args],env=env,text=True,capture_output=True,timeout=60);records.append({'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr});(out/'report.json').write_text(json.dumps(records,indent=2)+'\n');assert r.returncode==0,records
print('PASS: actual reader extents239/228, conditional bounded-lookup and enclosed-word laws')
