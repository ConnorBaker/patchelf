"""Run the literal source-Useful proof consumer against an established coherent build.
Extract ../sources-and-fixtures.tar.gz first. This diagnostic writes no ELF files.
"""
import argparse,pathlib,json,subprocess,os,hashlib
p=argparse.ArgumentParser(description=__doc__)
for name in ['lake','mathlib','imports','fixtures','cases','out']:p.add_argument('--'+name,type=pathlib.Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False);env={k:os.environ[k] for k in ('HOME','PATH') if k in os.environ};env['LEAN_PATH']=str(a.imports.resolve());source=pathlib.Path(__file__).resolve().with_name('PackagingUsefulWitness.lean');expected=source.with_name('results.json');results=[];sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();cases=json.loads(a.cases.read_text())
for old in json.loads(expected.read_text()):
 c=next(x for x in cases if x['case']==old['case']);f=(a.fixtures/c['fixture']).resolve();assert sha(f)==c['sha256'];command=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run',str(source),str(f),c['text']];r=subprocess.run(command,cwd=a.mathlib.resolve(),env=env,capture_output=True,text=True,timeout=300);assert sha(f)==c['sha256'];result={'case':c['case'],'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'input_sha256':c['sha256'],'text':c['text']};assert result==old,result;results.append(result);(a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n');print(c['case'],r.returncode,flush=True)
