"""Recheck the ordered model and consume actual source-selected i386 prefixes."""
import argparse,ast,hashlib,json,os,shutil,subprocess,tarfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('lean','traces','files-root','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a={k:v.resolve() for k,v in vars(a).items()};out=a['out'];out.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins=json.loads((here/'reader-source.json').read_text());archive=here/'reader-source.tar.xz'
assert H(archive)==pins['archive_sha256']
with tarfile.open(archive) as tar:
 assert {m.name for m in tar.getmembers()}=={r['path'] for r in pins['members']}
 for member in tar.getmembers():
  dest=out/member.name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(tar.extractfile(member).read())
for row in pins['members']:assert H(out/row['path'])==row['sha256']
mods=['OrderedRelative','SourcePhase','PhaseLaw','Controls','Audit','ObserveMain']
for m in mods:shutil.copyfile(here/(m+'.lean'),out/(m+'.lean'))
env=dict(os.environ,LEAN_PATH=str(out))
commands=[]
def run(argv,label):
 r=subprocess.run(argv,cwd=out,env=env,capture_output=True,text=True)
 (out/(label+'.stdout')).write_text(r.stdout);(out/(label+'.stderr')).write_text(r.stderr)
 commands.append({'argv':[str(x) for x in argv],'exit':r.returncode})
 assert r.returncode==0,(label,r.stdout,r.stderr)
 return r.stdout
for m in ['Layout','Basic','ClassView','ClassPages','PathBytes','ClassPlacement']:
 f='Patchelf/Elf/'+m;run([a['lean'],'-o',f+'.olean',f+'.lean'],'compile-'+m)
for m in mods[:-1]:run([a['lean'],'-o',m+'.olean',m+'.lean'],'compile-'+m)
data=json.loads(a['traces'].read_text());files={}
for f in a['files_root'].rglob('*'):
 if f.is_file() and f.name.startswith(('normal-','split-','carry-')):files.setdefault(H(f),f)
cases=[]
for name,d in data.items():
 positions=list(map(int,name.split('-')[1]))
 for count,runs in d['runs'].items():
  for r in runs:
   assert int(r['bias'],16)==0x400000
   raw=bytes.fromhex(r['final']);want=[int.from_bytes(raw[x:x+4],'little') for x in positions[:int(count)]]
   cases.append((name,int(count),files[r['file']],r,want))
lines=run([a['lean'],'--run','ObserveMain.lean',*[c[2] for c in cases]],'actual-source').splitlines()
assert len(lines)==len(cases)==36
receipt=[]
for (name,count,file,r,want),line in zip(cases,lines):
 observed,trace,final=map(ast.literal_eval,line.split('|'))
 assert trace==[int(x,16) for x in r['reads']] and final==want,(name,line,want)
 receipt.append({'case':name,'prefix':count,'input_sha256':H(file),'initial_observation':observed,'consulted':trace,'final_words':final,'guest_final_bytes':r['final']})
report={'result':'PASS','commands':commands,'lean_sha256':H(a['lean']),'reader_source_sha256':H(out/'Patchelf/Elf/ClassPlacement.lean'),'reader_artifact_sha256':H(out/'Patchelf/Elf/ClassPlacement.olean'),'traces_sha256':H(a['traces']),'source_sha256':{m:H(here/(m+'.lean')) for m in mods},'cases':receipt,'scope':'New kernel/model and actual-source-reader checks against36 previously recorded guest traces; no new native loader run or general loader adequacy.'}
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print('PASS:36 actual-source cases and36 kernel controls')
