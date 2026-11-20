import hashlib,importlib.util,json,os,re,struct,subprocess
from pathlib import Path
import argparse
P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
for key in ['source','editor','provider','lean','lean-path','out']:ap.add_argument('--'+key,required=True)
a=ap.parse_args();W=Path(a.out).resolve();W.mkdir()
CLI=Path(a.editor).resolve()
SOURCE=Path(a.source).resolve()
PROVIDER=Path(a.provider).resolve()
TEXT='GLIBCXX_3.4.32'
assert hashlib.sha256(CLI.read_bytes()).hexdigest()=='c4eda21558c9ede7a5bb63516b2b2999fa7c0e21a6b807cc9314dbf3370248e6'
assert hashlib.sha256(PROVIDER.read_bytes()).hexdigest()=='5afe80c1e8a97815a3f80ab992e3c8903682cbc84d1da9c4fd1ede03ae0fdead'
sha=lambda b:hashlib.sha256(b).hexdigest()
def run(argv,**kw):
 r=subprocess.run([str(x) for x in argv],capture_output=True,timeout=45,env={'PATH':'/usr/bin:/bin','LC_ALL':'C',**kw.pop('env',{})},**kw)
 return {'argv':[str(x) for x in argv],'exit':r.returncode,'stdout':r.stdout.decode(errors='replace'),'stderr':r.stderr.decode(errors='replace')}
spec=importlib.util.spec_from_file_location('recovery',str(P/'bounded-versions.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
base=SOURCE.read_bytes();assert sha(base)=='0381b7429cb97428c64f8401a0757a10bee934d58574f7ccfe09cf57b8aaadb3'
(W/TEXT).mkdir();(W/TEXT/PROVIDER.name).write_bytes(PROVIDER.read_bytes())
report={'cli':{'path':str(CLI),'sha':sha(CLI.read_bytes())},'source':{'path':str(SOURCE),'sha':sha(base)},'provider':{'path':str(PROVIDER),'sha':sha(PROVIDER.read_bytes())},'text':TEXT,'cases':{}}
for label,point in [('ordinary',None),('covered',67336),('adjacent',67328),('shoff',40)]:
 d=W/label;d.mkdir();src=bytearray(base)
 if point is not None:struct.pack_into('<QQQQQ',src,64+56*6+8,point,0,0,8,8)
 (d/'source').write_bytes(src)
 shoff=struct.unpack_from('<Q',src,40)[0];ss,sn=struct.unpack_from('<HH',src,58);assert (shoff,ss,sn)==(65960,64,28)
 sizeword=shoff+21*ss+32;assert struct.unpack_from('<Q',src,sizeword)[0]==512
 relay=bytearray(src);new=(len(src)+7)//8*8;relay.extend(bytes(new-len(relay)));relay.extend(src[shoff:shoff+ss*sn]);struct.pack_into('<Q',relay,new+21*ss+32,528);struct.pack_into('<Q',relay,40,new)
 assert relay[shoff:shoff+ss*sn]==src[shoff:shoff+ss*sn]
 (d/'relay').write_bytes(relay)
 grown=bytearray(src);struct.pack_into('<Q',grown,sizeword,528);(d/'growth').write_bytes(grown)
 row={'point':point,'oldShTable':[shoff,ss*sn],'newShTable':[new,ss*sn],'files':{},'commands':{}}
 for policy in ['direct','growth','relay']:
  inp=d/('source' if policy=='direct' else policy);out=d/(policy+'.set')
  cmd=run([CLI,'--set-rpath',TEXT,'--output',out,inp]);row['commands'][policy]=cmd
  if cmd['exit']==0:
   row['commands'][policy+'.repeat']=run([CLI,'--set-rpath',TEXT,'--output',d/(policy+'.repeat'),out])
   row['commands'][policy+'.remove']=run([CLI,'--remove-rpath','--output',d/(policy+'.removed'),out])
 for f in sorted(d.iterdir()):
  b=f.read_bytes();f.chmod(0o755);p=struct.unpack_from('<IIQQQQQQ',b,64+56*6)
  native=run([f,'--version'],cwd=W,env={'LD_DEBUG':'libs'})
  calls=re.findall(r'calling init: (.*libapt-private.so.0.0)\s*$',native['stderr'],re.M)
  trace=d/(f.name+'.loader.log');trace.write_text(native.pop('stderr'));native['loaderLog']=str(trace);native['privateProvider']=calls
  row['files'][f.name]={'sha':sha(b),'size':len(b),'e_shoff':struct.unpack_from('<Q',b,40)[0],'oldShTablePreserved':b[shoff:shoff+ss*sn]==src[shoff:shoff+ss*sn],'payload':b[p[2]:p[2]+p[5]].hex(),'versions':m.version_views(b),'print':run([CLI,'--print-rpath',f]),'native':native}
 row['sourceUnchanged']=sha((d/'source').read_bytes())==sha(src);report['cases'][label]=row
 assert SOURCE.read_bytes()==base
(W/'report.json').write_text(json.dumps(report,indent=2)+'\n')
for label,row in report['cases'].items():
 print(label,[(k,v['exit'],v['stderr'].strip()) for k,v in row['commands'].items()])
 print([(k,v['native']['exit'],v['native']['stdout'].strip(),v['native']['privateProvider']) for k,v in row['files'].items() if k in ['source','relay.set','growth.set','relay.removed']])

files=[str(W/c/f) for c in report['cases'] for f in ['source','growth.set','relay.set','relay.repeat','relay.removed']]
for name in ['Probe','RoleNames']:
 cmd=[a.lean,'--run',str(P.parent/(name+'.lean')),str(W/'ordinary/source'),*files]
 r=subprocess.run(cmd,capture_output=True,timeout=90,env={'PATH':'/usr/bin:/bin','LEAN_PATH':a.lean_path})
 (W/(name+'.stdout')).write_bytes(r.stdout);(W/(name+'.stderr')).write_bytes(r.stderr)
 assert r.returncode==0 and not r.stderr,(name,r.returncode,r.stderr)
assert all('equalNames=true' in x for x in (W/'Probe.stdout').read_text().splitlines())
assert all(x.count('equalAll=true')==2 for x in (W/'RoleNames.stdout').read_text().splitlines())
subprocess.run(['python3',str(P/'compare.py'),str(W)],check=True)
digests={c:{f:report['cases'][c]['files'][f]['sha'] for f in report['cases'][c]['files']} for c in report['cases']}
assert digests==json.loads((P/'expected-targets.json').read_text())
(W/'target-digests.json').write_text(json.dumps(digests,indent=2)+'\n')
print('PASS: exact target digests, both version views, actual names/paths, retained payload contrast, and native provider switching')
