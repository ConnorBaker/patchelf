#!/usr/bin/env python3
"""Independent raw/public scalar/typed trajectory checks, with negative oracle control."""
import argparse,hashlib,json,os,pathlib,struct,subprocess,tempfile
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=argparse.ArgumentParser(description=__doc__)
for n in ['parent-bundle','build','drivers','late-alias','mem-alias','own-input','lake','mathlib']:p.add_argument('--'+n,required=True,type=pathlib.Path)
a=p.parse_args();r=json.loads((a.build/'result.json').read_text());assert r['status']=='pass'
for n,v in r['sources'].items():assert sha(a.build/'olean'/(n+'.olean'))==v['artifact_sha256']
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};env['LEAN_PATH']=str(a.build/'olean')
m=json.loads((a.parent_bundle/'manifest.json').read_text());assert m['lean_commit'] in subprocess.check_output([str(a.lake),'env','lean','--version'],cwd=a.mathlib,env=env,text=True);assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a.mathlib,env=env,text=True).strip()==m['mathlib_commit']
out=pathlib.Path(tempfile.mkdtemp(prefix='typed-paired-replay-'));cases=[]
def oracle(actual,expected):
 assert actual==expected,{'actual':actual,'expected':expected}
for name,src,text,h,expected in [('late-alias',a.late_alias,'xxxxxxxx','282a9ce713f1bcbe91c149c1f7226cd4d034ff377ea1e89b8bb62abbbcc31cf0','821b2864747509755a26182a794a4895553ec59efb1de7bda632c1ce5850398e'),('mem-alias',a.mem_alias,'xxxxxxxx','4c707aa5807bba967e4f015b8e638aad27107ac83ebc51d275d1e5f03951108e',None),('untouched-fields',a.own_input,'/example','680dbbb3f7e4b714bfa7bb4d52e5ea1ec5c61858791c51b6d0cd3cedef51a7a0','88585a47bc26cebb547a7f22d3baac8f79eff082df01800ca20b5cb1fbcfe280')]:
 assert sha(src)==h; runs=[]
 for module in ['ScalarRawMain','TypedRawMain','RunInsertion','TypedRunInsertion']:
  driver=a.parent_bundle/m['modules'][module]['file'] if module=='RunInsertion' else a.drivers/module/(module+'.lean')
  assert sha(driver)==r['sources'][module]['source_sha256'];dst=out/(name+'-'+module+'.elf');cmd=[str(a.lake),'env','lean','-DmaxHeartbeats=200000','--run',str(driver),str(src),str(dst),'runpath',text];q=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=180)
  record={'module':module,'exit':q.returncode,'stdout':q.stdout,'stderr':q.stderr};assert q.returncode==0,record;record['sha256']=sha(dst)
  if expected:oracle(record['sha256'],expected)
  runs.append(record)
 assert len({x['sha256']for x in runs})==1
 b=src.read_bytes();t=(out/(name+'-TypedRunInsertion.elf')).read_bytes();ph=struct.unpack_from('<Q',b,32)[0];count=struct.unpack_from('<H',b,56)[0];stack=next(i for i in range(count)if struct.unpack_from('<I',b,ph+56*i)[0]==0x6474e551);at=ph+56*stack+24
 observed={'stack_index':stack,'paddr_offset':at,'source_paddr':struct.unpack_from('<Q',b,at)[0],'target_paddr':struct.unpack_from('<Q',t,at)[0]}
 if name=='late-alias':assert observed=={'stack_index':5,'paddr_offset':368,'source_paddr':130528,'target_paddr':130080}
 if name=='untouched-fields':assert b[ph+56*stack:ph+56*(stack+1)]==t[ph+56*stack:ph+56*(stack+1)]
 cases.append({'name':name,'source_sha256':h,'mode':'runpath','text':text,'runs':runs,'observed':observed});assert sha(src)==h;print('PASS '+name,flush=True)
correct=cases[0]['runs'][0]['sha256'];wrong=('0'if correct[0]!='0'else'1')+correct[1:];rejected=False
try:oracle(correct,wrong)
except AssertionError:rejected=True
assert rejected
report={'status':'pass','cases':cases,'oracle_discrimination':{'same_oracle_correct_digest_passes':True,'changed_expected_digest':wrong,'rejected':rejected},'scope':'actual raw constructor and literal public entrypoints separately; complete output byte equality only on these three inputs; late alias refutes final pure typed PHT row equality, not transient prefix equality'}
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'report.json')
