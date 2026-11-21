from pathlib import Path
import hashlib,json,os,struct,subprocess,sys
D=Path(__file__).resolve().parent; P=D/'section-inputs/package'; O=D/'boundary-out';O.mkdir(exist_ok=True)
sentinel=b'SENTINEL';library=P/'libfixture.so'
def sha(x):return hashlib.sha256(x).hexdigest()
def rows(image):
 off=struct.unpack_from('<Q',image,40)[0];stride,count=struct.unpack_from('<HH',image,58)
 return [struct.unpack_from('<IIQQQQIIQQ',image,off+i*stride) for i in range(count)],off,stride
def observations(image):
 ss,table,stride=rows(image);active=[(i,s) for i,s in enumerate(ss) if s[1] not in (0,8) and s[5]]
 overlaps=[[i,j] for i,a in active for j,b in active if i<j and max(a[4],b[4])<min(a[4]+a[5],b[4]+b[5])]
 beyond=[i for i,s in active if s[4]+s[5]>len(image)]
 shOverlap=[i for i,s in active if max(table,s[4])<min(table+stride*len(ss),s[4]+s[5])]
 dy=next(s for s in ss if s[1]==6);pool=ss[dy[6]][4];paths=[]
 for pos in range(dy[4],dy[4]+dy[5],16):
  tag,idx=struct.unpack_from('<qQ',image,pos)
  if tag==0:break
  if tag in (15,29):paths.append([tag,image[pool+idx:image.index(0,pool+idx)].hex()])
 return dict(overlap=overlaps,beyond=beyond,shOverlap=shOverlap,paths=paths)
def guest(image):
 library.write_bytes(image)
 p=subprocess.run(['./app'],cwd=P,env={'LC_ALL':'C'},capture_output=True)
 return dict(exit=p.returncode,stdout=p.stdout.hex(),stderr=p.stderr.hex())
results=[]
for item in json.loads((D/'section-inputs/cases.json').read_text()):
 src=P/item['name'];original=src.read_bytes();oldGuest=guest(original)
 for family in ['previous','native']:
  editor=D/family;dest=O/(family+'-'+item['name']);dest.write_bytes(sentinel);dest.chmod(0o640)
  argv=[str(editor),'--force-rpath','--set-rpath','libdemo.so','--output',str(dest),str(src)]
  p=subprocess.run(argv,capture_output=True);out=dest.read_bytes();record=dict(case=item,editor=family,editorSHA=sha(editor.read_bytes()),argv=argv,exit=p.returncode,stdout=p.stdout.hex(),stderr=p.stderr.decode(),sourceSHA=sha(original),sourceUnchanged=src.read_bytes()==original,outputSHA=sha(out),mode=oct(dest.stat().st_mode&0o777),before=observations(original),guestBefore=oldGuest)
  if p.returncode==0:
   record.update(after=observations(out),guestAfter=guest(out),changedBytes=[[i,a,b] for i,(a,b) in enumerate(zip(original,out)) if a!=b],size=len(out))
  else:record.update(sentinel=out==sentinel)
  assert record['sourceUnchanged']
  assert record['guestBefore']['exit']==22
  if p.returncode:assert record['sentinel'] and record['mode']=='0o640'
  else:assert record['guestAfter']['exit']==22
  results.append(record)
(D/'boundaries.json').write_text(json.dumps(results,indent=2)+'\n')
for r in results:print(r['editor'],r['case']['name'],r['exit'],r['stderr'].strip(),r.get('after',{}).get('overlap'))
