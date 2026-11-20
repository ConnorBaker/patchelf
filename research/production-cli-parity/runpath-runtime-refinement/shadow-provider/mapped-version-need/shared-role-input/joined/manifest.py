from pathlib import Path
import json,sys
d=Path(sys.argv[1]); b=Path(sys.argv[2]); args=d/'names';args.mkdir(exist_ok=True)
names={'old':b'libchoice.so','new':b'other.so','missing':b'missing','missingso':b'missing.so','unused':b'unused','invalid':b'\xffunused','z':b'z'}
for k,v in names.items():(args/k).write_bytes(v)
opts={'cycle':['old,new','new,old'],'cycle-reversed':['new,old','old,new'],'last-wins':['old,missingso','old,new'],'last-identity':['old,new','old,old'],'irrelevant-bytes':['invalid,z','old,new'],'provider-only':['new,old','missing,unused'],'two-consumers':['old,new','new,old']}
rows=[]
for c in json.loads((b/'simultaneous.json').read_text())['cases']:
 s=b/'simultaneous'/c['source'];case=c['case'];rows.append([c['source']+'/'+case,s,Path(str(s)+'.'+case),'ok' if c['status']==0 else 'refuse',*opts[case]])
for packet,folder,exts in [('semantic-chain','semantic-chain',('in','out')),('notes','notes',('source','output'))]:
 for c in json.loads((b/(packet+'.json')).read_text()):
  s=b/folder/c['label'];rows.append([packet+'/'+c['label'],str(s)+'.'+exts[0],str(s)+'.'+exts[1],'ok' if c['status']==0 else 'refuse','old,new'])
(d/'manifest.tsv').write_text('\n'.join('\t'.join(map(str,r)) for r in rows)+'\n')
import subprocess
ref='1ffb34d1:research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/'
for packet in ['occurrence-eed','raw-eed']:
 ds=json.loads(subprocess.check_output(['git','show',ref+packet+'.json']))
 for c in ds['cases']:
  case=c['case']; folder=b/packet
  if packet=='occurrence-eed':
   s=folder/case;t=folder/(case+'.out');pairs=opts['cycle'] if case.startswith('cycle') else ['old,new']
  else:
   s=folder/c['version'];t=folder/(c['version']+'.'+case);pairs=[]
   for x,y in c['options']:
    for k in (x,y):(args/k).write_bytes(bytes.fromhex(k))
    pairs.append(x+','+y)
  rows.append([packet+'/'+t.name,s,t,'ok' if c['status']==0 else 'refuse',*pairs])
(d/'manifest.tsv').write_text('\n'.join('\t'.join(map(str,r)) for r in rows)+'\n')
if len(sys.argv)>3:
 base=Path(sys.argv[3])
 for c in json.loads((base/'results.json').read_text())['cases']:
  if c['edit']!='optional':continue
  request=c['request'];target=base/(c['case']+'-'+request+'-optional.so')
  (args/'oldso').write_bytes(b'old.so');(args/('req'+request)).write_bytes(request.encode())
  rows.append(['unversioned/'+target.name,base/(c['case']+'.so'),target,'ok' if c['rc']==0 else 'refuse','oldso,req'+request])
 (d/'manifest.tsv').write_text('\n'.join('\t'.join(map(str,r)) for r in rows)+'\n')
