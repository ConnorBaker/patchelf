import sys,json,shutil,struct,hashlib,os,stat,subprocess
from pathlib import Path
import argparse
ap=argparse.ArgumentParser()
for flag in ['out','source','scanner','cpp','native','lean','imports','replacement']:
 ap.add_argument('--'+flag,required=True,type=Path)
ap.add_argument('--tools',nargs='+',choices=['cpp','f676','acf1'],default=['cpp','f676','acf1'])
args=ap.parse_args()
dst,src,scanner,cpp,native,lean,libs=(getattr(args,k).resolve() for k in ['out','source','scanner','cpp','native','lean','imports'])
wrapper=Path(__file__).resolve().parent.parent/'Normal.lean'
dst.mkdir()
replacement=args.replacement.read_bytes().decode('ascii')
def hashdata(b):return hashlib.sha256(b).hexdigest()
def read(file):
 b=file.read_bytes();ph=struct.unpack_from('<Q',b,32)[0];sh=struct.unpack_from('<Q',b,40)[0];pn=struct.unpack_from('<H',b,56)[0];n,idx=struct.unpack_from('<HH',b,60)
 sections=[struct.unpack_from('<IIQQQQIIQQ',b,sh+64*i) for i in range(n)]
 seg=[struct.unpack_from('<IIQQQQQQ',b,ph+56*i) for i in range(pn)]
 start,size=sections[idx][4:6]
 def sectionname(i):return b[start+i:start+size].split(b'\0',1)[0].decode()
 names={sectionname(k[0]):k for k in sections}
 dt=next(k for k in sections if k[1]==6)
 rows=[]
 for j in range(dt[4],dt[4]+dt[5],16):
  t,v=struct.unpack_from('<QQ',b,j)
  if t==0:break
  if t in (15,29):rows.append((t,v))
 assert len(rows)==1
 tag,ix=rows[0];stringtab=sections[dt[6]];i=stringtab[4]+ix;text=b[i:stringtab[4]+stringtab[5]].split(b'\0',1)[0].decode()
 named=names.get('.note.nixos.ldcache')
 note=None if not named else {'off':named[4],'size':named[5],'bytes':b[named[4]:named[4]+named[5]].hex()}
 noteSeg=[{'off':k[2],'size':k[5],'bytes':b[k[2]:k[2]+k[5]].hex()} for k in seg if k[0]==4]
 return dict(tag=tag,text=text,sha=hashdata(b),size=len(b),named=note,noteSegments=noteSeg,mode=stat.S_IMODE(file.stat().st_mode))
orig=read(src);assert orig['named'] and orig['sha']=='3f5d7fd71ea1e6773abda8364c47a3d81629e0593310fb84d2e5596a8927ef25'
from re import findall
refs=list(dict.fromkeys(findall(r'/nix/store/([^/:]{32}-[^/:]+)',orig['text'])))
def scans(p):
 r=subprocess.run([scanner,p,*refs],capture_output=True,text=True,check=True);return sorted(r.stdout.splitlines())
base=dst/'src';shutil.copy2(src,base)
report={'input':str(src),'original':orig,'sourceReferences':scans(base),'scannerQueries':refs,'cases':{}}
def save():(dst/'report.json').write_text(json.dumps(report,indent=2)+'\n')
save()
for kind,cmd in [('f676',[native]),('cpp',[cpp]),('acf1',[lean,'--run',wrapper])]:
 if kind not in args.tools:continue
 for which,force in [('unchanged',orig['tag']==15),('other',orig['tag']!=15),('changed',False)]:
  output=dst/(kind+'-'+which);output.write_bytes(b'sentinel');output.chmod(0o600)
  argv=[*cmd,*(['--force-rpath'] if force else []),'--set-rpath',(replacement if which=='changed' else orig['text']),'--output',output,base]
  env=dict(os.environ,LEAN_PATH=str(libs));env.pop('PATCHELF_DEBUG',None)
  proc=subprocess.run(argv,env=env,capture_output=True,text=True,timeout=1200)
  r={'status':proc.returncode,'stdout':proc.stdout,'stderr':proc.stderr,'sourceUnchanged':read(base)==orig,'sentinel':output.read_bytes()==b'sentinel'}
  if not proc.returncode:
   after=read(output);r.update(after=after,refs=scans(output),sameFile=orig['sha']==after['sha'],sameNamed=orig['named']==after['named'],sameMappedNotes=orig['noteSegments']==after['noteSegments'])
  report['cases'][kind+'-'+which]=r;save();print(kind,which,proc.returncode,r.get('sameFile'),r.get('sameNamed'),r.get('sameMappedNotes'),flush=True)

expected={'unchanged':'3f5d7fd71ea1e6773abda8364c47a3d81629e0593310fb84d2e5596a8927ef25',
          'other':'3009e92f15e9c063c85e94f74a9d2eff75d7a96777ade26519786267f5c158e9',
          'changed':'ec09cdeb33e65a1e9f7adc02a499fd29cdccd8d9167d9d077f772a66d799a375'}
for k,r in report['cases'].items():
 action=k.split('-')[1]
 assert r['status']==0 and r['after']['sha']==expected[action] and r['sourceUnchanged'],k
 assert r['after']['mode']==0o600 and not r['stdout'] and not r['stderr']
 assert (r['sameNamed'] and r['sameMappedNotes'])==(action!='changed')
