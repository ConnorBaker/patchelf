#!/usr/bin/env python3
"""Build the isolated trailing-path trial on the reproduced consistent313 parent."""
import argparse,hashlib,json,os,pathlib,shutil,struct,subprocess,tempfile,time
p=argparse.ArgumentParser(description=__doc__)
for n in ['bundle','build','lake','mathlib']:p.add_argument('--'+n,required=True,type=pathlib.Path)
p.add_argument('--out',type=pathlib.Path);a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
b=a.bundle.resolve();d=a.build.resolve();m=json.loads((b/'manifest.json').read_text());r=json.loads((d/'result.json').read_text());assert r['status']=='pass' and len(m['modules'])==313
for n,v in m['modules'].items():
 assert sha(b/v['file'])==v['sha256']==r['sources'][n]['source_sha256'],n
 assert sha(d/'olean'/(n+'.olean'))==r['sources'][n]['artifact_sha256'],n
manifest=json.loads((here/'package-manifest.json').read_text())
for name,h in manifest['pinned_files'].items():assert sha(here/name)==h,name
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}}
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a.mathlib,env=env,text=True).strip()==m['mathlib_commit']
version=subprocess.check_output([str(a.lake),'env','lean','--version'],cwd=a.mathlib,env=env,text=True);assert m['lean_commit'] in version and m['lean_version'] in version
out=a.out.resolve() if a.out else pathlib.Path(tempfile.mkdtemp(prefix='trailing-none-replay-'))
if a.out:out.mkdir(parents=True,exist_ok=False)
shutil.copytree(d/'olean',out/'imports');attempts=[]
for name in ['TrailingPathRemoval','CheckedTrailingRemoval','TrailingRemovalMain']:
 cmd=['python3',str(here/'compile-leaf.py'),str(out),name,str(here/'sources'/(name+'.lean')),str(a.lake),str(a.mathlib)]
 x=subprocess.run(cmd,env=env,cwd=a.mathlib,capture_output=True,text=True);(out/(name+'.build.log')).write_text(x.stdout+x.stderr);assert x.returncode==0,x.stdout+x.stderr;attempts.append(json.loads(x.stdout))
env['LEAN_PATH']=str(out/'imports');records=[]
def dynamic(buf):
 assert buf[:6]==b'\x7fELF\x02\x01';ph=struct.unpack_from('<Q',buf,32)[0];sz,n=struct.unpack_from('<HH',buf,54)
 row,=[struct.unpack_from('<IIQQQQQQ',buf,ph+i*sz) for i in range(n) if struct.unpack_from('<I',buf,ph+i*sz)[0]==2]
 return row
original=(here/'fixtures/original.elf').read_bytes();dyn=dynamic(original);base=dyn[2];slot=dyn[5]//16-2;assert struct.unpack_from('<QQ',original,base+slot*16)==(0x6ffffff9,3)
for tag,mode in [(29,'runpath'),(15,'rpath')]:
 for index,text in [(100,'shared'),(0,'empty')]:
  data=bytearray(original);struct.pack_into('<QQ',data,base+slot*16,tag,index);label=mode+'-'+text;src=out/(label+'.source.elf');dst=out/(label+'.target.elf');src.write_bytes(data)
  cmd=[str(a.lake),'env','lean','-DmaxHeartbeats=200000','--run',str(here/'sources/TrailingRemovalMain.lean'),str(src),str(dst)];t=time.monotonic();x=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True);elapsed=time.monotonic()-t
  (out/(label+'.stdout')).write_text(x.stdout);(out/(label+'.stderr')).write_text(x.stderr);assert x.returncode==0 and x.stderr=='' and x.stdout=='effect=certified;sameSize=true\n'
  target=dst.read_bytes();changed=[i for i,(u,v) in enumerate(zip(data,target)) if u!=v];assert len(target)==len(data) and changed==[base+slot*16] and target[changed[0]]==0
  records.append({'label':label,'request':None,'source_sha256':sha(src),'target_sha256':sha(dst),'source_path_text_index':index,'source_path_text':text,'changed_bytes':changed,'stdout':x.stdout,'stderr':x.stderr,'exit':x.returncode,'seconds':elapsed,'command':cmd})
inserted=bytearray((here/'fixtures/inserted-first-path.elf').read_bytes());dr=dynamic(inserted);rows=[]
for i in range(dr[5]//16):
 row=bytes(inserted[dr[2]+16*i:dr[2]+16*(i+1)])
 if struct.unpack_from('<Q',row)[0]==0:break
 rows.append(row)
assert struct.unpack_from('<Q',rows[0])[0]==29;rows=rows[1:]+rows[:1];inserted[dr[2]:dr[2]+len(rows)*16]=b''.join(rows);bad=out/'watch-refusal.source.elf';bad.write_bytes(inserted)
cmd=[str(a.lake),'env','lean','-DmaxHeartbeats=200000','--run',str(here/'sources/TrailingRemovalMain.lean'),str(bad),str(out/'watch-refusal.target.elf')];x=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True);assert x.returncode!=0 and 'unique adjacent allocated PROGBITS watch required' in x.stderr and not (out/'watch-refusal.target.elf').exists()
refusal={'source_sha256':sha(bad),'source_profile':'sole trailing RUNPATH in retained insertion output','request':None,'exit':x.returncode,'stdout':x.stdout,'stderr':x.stderr,'command':cmd,'meaning':'SourceProfile suffices for raw construction, not the elected public context; actual source watch refuses.'}
report={'status':'pass','scope':'Isolated bounded raw-construction/prefix theorems and finite SAME checked None effect. Whole standalone useful checked-success is OPEN.','parent_manifest_sha256':sha(b/'manifest.json'),'parent_result_sha256':sha(d/'result.json'),'version':version.strip(),'environment_keys':sorted(env),'builds':attempts,'positive_cases':records,'watch_refusal':refusal};(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'report.json')
