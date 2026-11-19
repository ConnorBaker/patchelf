#!/usr/bin/env python3
"""Read-only fixed-input ecological check using the already-built Useful witness CLI."""
import argparse,hashlib,json,os,pathlib,signal,struct,subprocess,tempfile
p=argparse.ArgumentParser(description=__doc__)
for n in ['bundle','build','lake','mathlib']:p.add_argument('--'+n,required=True,type=pathlib.Path)
p.add_argument('--sample',type=pathlib.Path,default=pathlib.Path(__file__).with_name('sample.json'))
p.add_argument('--out',type=pathlib.Path);p.add_argument('--timeout',type=int,default=60)
p.add_argument('--role',action='append',help='Run only named roles from the fixed sample; default all six')
p.add_argument('--input-dir',type=pathlib.Path,help='Read hash-identical copies named ROLE.elf instead of original paths')
a=p.parse_args()
a.lake=a.lake.resolve();a.mathlib=a.mathlib.resolve()
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
b=a.bundle.resolve();build=a.build.resolve();m=json.loads((b/'manifest.json').read_text());r=json.loads((build/'result.json').read_text());assert r['status']=='pass'
assert len(m['modules'])==313
for n,v in m['modules'].items():
 assert sha(b/v['file'])==v['sha256']==r['sources'][n]['source_sha256'],n
 assert sha(build/'olean'/(n+'.olean'))==r['sources'][n]['artifact_sha256'],n
assert m['modules']['UsefulWitnessMain']['sha256']=='bf189c42f73c82258b65bfe58413033ef2688f2feb1c1288672f15536a899205'
sample=json.loads(a.sample.read_text());out=a.out.resolve() if a.out else pathlib.Path(tempfile.mkdtemp(prefix='useful-ecological-'))
if a.out:out.mkdir(parents=True,exist_ok=False)
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}}
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a.mathlib,env=env,text=True).strip()==m['mathlib_commit']
version=subprocess.check_output([str(a.lake),'env','lean','--version'],cwd=a.mathlib,env=env,text=True)
assert m['lean_commit']in version and m['lean_version']in version
env['LEAN_PATH']=str(build/'olean')
report={'status':'running','sample_sha256':sha(a.sample),'manifest_sha256':sha(b/'manifest.json'),'build_result_sha256':sha(build/'result.json'),'request':{'mode':'runpath','utf8_hex':'7878787878787878'},'selection':sample['selection'],'cases':[],'limits':'Six preselected roles only; no port-wide statistics. No input or target executed natively. No source guard changes. First surfaced admission result only; no inference about guards not reached.'}
assert not a.role or set(a.role)<=set(sample['predefined_roles'])
for i,c in enumerate(sample['cases']):
 if a.role and c['role'] not in a.role:continue
 src=(a.input_dir/(c['role']+'.elf')) if a.input_dir else pathlib.Path(c['path'])
 if not a.input_dir:assert src.resolve()==pathlib.Path(c['resolved_path'])
 src=src.resolve()
 assert sha(src)==c['sha256'],c['role']
 data=src.read_bytes();assert data[:6]==b'\x7fELF\x02\x01'and int.from_bytes(data[18:20],'little')==183
 phoff=struct.unpack_from('<Q',data,32)[0];stride,count=struct.unpack_from('<HH',data,54)
 ps=[struct.unpack_from('<IIQQQQQQ',data,phoff+j*stride)for j in range(count)]
 tags=[]
 for ph in ps:
  if ph[0]==2:
   for off in range(ph[2],ph[2]+ph[5],16):
    tag,val=struct.unpack_from('<QQ',data,off)
    if tag==0:break
    tags.append(tag)
 metadata={'elf_type':int.from_bytes(data[16:18],'little'),'machine':183,'program_count':count,'has_PT_PHDR':any(x[0]==6 for x in ps),'has_RPATH':15 in tags,'has_RUNPATH':29 in tags,'pathless':not(15 in tags or 29 in tags)}
 target=out/(str(i)+'-output.elf');tsv=out/(str(i)+'.tsv');tsv.write_text('\t'.join([c['role'],str(src),'runpath','xxxxxxxx',str(target)])+'\n')
 cmd=[str(a.lake),'env','lean','-DmaxHeartbeats=200000','--run',str(b/m['modules']['UsefulWitnessMain']['file']),str(tsv)]
 try:
  child=subprocess.Popen(cmd,cwd=a.mathlib,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
  stdout,stderr=child.communicate(timeout=a.timeout)
  status='success'if'\tliteralUseful=certified;publicRun=ok;'in stdout else'admission-failure'if'\terror:'in stdout else'harness-or-runtime-failure'
  result={'status':status,'exit':child.returncode,'stdout':stdout,'stderr':stderr}
 except subprocess.TimeoutExpired:
  try:os.killpg(child.pid,signal.SIGKILL)
  except ProcessLookupError:pass
  stdout,stderr=child.communicate()
  result={'status':'timeout','timeout_seconds':a.timeout,'stdout':stdout,'stderr':stderr,'process_group_terminated':True}
 assert sha(src)==c['sha256'],'input changed'
 result.update(role=c['role'],source=c['resolved_path'],source_sha256=c['sha256'],bytes=len(data),source_metadata=metadata,command=cmd,emitted_target_sha256=sha(target)if target.exists()else None,input_hash_unchanged=True)
 if result['status']=='success':assert target.exists()
 report['cases'].append(result);(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(c['role']+': '+result['status']+' '+result.get('stdout','').strip(),flush=True)
report['status']='completed';(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'report.json')
