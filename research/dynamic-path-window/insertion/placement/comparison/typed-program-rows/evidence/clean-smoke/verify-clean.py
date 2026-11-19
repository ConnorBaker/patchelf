import hashlib,json,os,shutil,subprocess,sys,tarfile
from pathlib import Path
archive,evidence,driver,build,sdk,mathlib,oracle,d=map(lambda s:Path(s).resolve(),sys.argv[1:])
d.mkdir(exist_ok=False)
H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
assert H(archive)=='21c61a4dcf8be66dce89f9fc780893a6bc627c6d89ebc7dcfeb2d8a534af3d06'
with tarfile.open(archive) as t: t.extractall(d,filter='data')
parent=d/'insertion-reproduction'
ev=d/'evidence'
shutil.copytree(evidence,ev)
shutil.copyfile(driver,d/'TypedRunInsertion.lean')
result=json.loads((build/'result.json').read_text()); assert result['status']=='pass'
for k,v in result['sources'].items(): assert H(build/'olean'/(k+'.olean')) == v['artifact_sha256']
assert H(d/'TypedRunInsertion.lean')==result['sources']['TypedRunInsertion']['source_sha256']
manifest=json.loads((parent/'manifest.json').read_text()); assert len(manifest['modules'])==185
for n,x in manifest['modules'].items():
    assert H(parent/x['file'])==x['sha256']==result['sources'][n]['source_sha256']
tests=json.loads((parent/'tests.json').read_text()); assert all(H(parent/f)==s for f,s in tests['fixtures'].items())
alias=d/'stack-alias.elf'
def run_script(tool,argv):
    return subprocess.run([sys.executable,tool,*map(str,argv)],capture_output=True,text=True,check=True).stdout
assert run_script(ev/'adversarial/make-stack-alias.py',[parent/'original-no-spare.elf',alias]).strip()==H(alias)
assert H(alias)=='282a9ce713f1bcbe91c149c1f7226cd4d034ff377ea1e89b8bb62abbbcc31cf0'
common={k:v for k,v in os.environ.items() if k in ('PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME')}
env={**common,'LEAN_PATH':str(build/'olean')}
lake=sdk/'bin/lake'
def ext(args):return subprocess.check_output(args,env=env,cwd=mathlib,text=True).strip()
assert manifest['lean_commit'] in ext([lake,'env','lean','--version'])
assert manifest['mathlib_commit']==ext(['git','rev-parse','HEAD'])
runs=[]
for src,op,sha in [(parent/'original-no-spare.elf','runpath','14ed6d1ce4c33f48ed9c0afe6dfe567b3cbb21ec07835fa9b951132ac3beb24e'),(parent/'original-no-spare.elf','roundtrip','ce3e247aa6c83117e1b43f0bf13e759f70e96f758cbb87f19805e16ef2a230ac'),(alias,'runpath','821b2864747509755a26182a794a4895553ec59efb1de7bda632c1ce5850398e'),(parent/'occupied.elf','runpath',None)]:
    for cli in [parent/'sources/RunInsertion.lean',d/'TypedRunInsertion.lean']:
        text='xxxxxxxx' if src == alias else '/example'
        name=cli.stem+'.'+src.stem+'.'+op
        dst=d/(name+'.elf')
        saved=H(src)
        out=subprocess.run([lake,'env','lean','-DmaxHeartbeats=200000','--run',cli,src,dst,op,text],cwd=mathlib,env=env,capture_output=True,text=True,timeout=180)
        assert H(src)==saved
        assert out.stdout=='' and out.returncode==(1 if sha is None else 0),(name,out.stderr,out.stdout)
        if sha is None: assert out.stderr=='uncaught exception: unclaimed zero gaps unavailable\n' and not dst.exists()
        else: assert out.stderr=='' and H(dst)==sha,name
        runs.append(dict(name=name,request_text=text,input_sha256=saved,expected_output_sha256=sha,exit=out.returncode,stderr=out.stderr))
        print('Verified',name,flush=True)
def check_report(script,record,args):
    r=run_script(ev/'shrink'/script,args)
    assert json.loads(r)==json.loads((ev/'shrink'/record).read_text())
    (d/record).write_text(r)
    return H(d/record)
inserted=d/'TypedRunInsertion.original-no-spare.runpath.elf'
rt=d/'TypedRunInsertion.original-no-spare.roundtrip.elf'
r=check_report('replay.py','observations.json',[oracle,inserted,rt,d/'oracle'])
r2=check_report('dead-tail.py','dead-tail.json',[oracle,inserted,d/'oracle-tail'])
report=dict(parent_archive=H(archive),parent_modules=len(manifest['modules']),compiled_artifacts_rehashed=len(result['sources']),checked=runs,upstream_observations_sha256=r,upstream_dead_tail_sha256=r2,scripts={str(x.relative_to(ev)):H(x) for x in [ev/'adversarial/make-stack-alias.py',ev/'shrink/replay.py',ev/'shrink/dead-tail.py']},scalar_driver=H(parent/'sources/RunInsertion.lean'),typed_driver=H(d/'TypedRunInsertion.lean'))
(d/'report.json').write_text(json.dumps(report,indent=2)+'\n')
