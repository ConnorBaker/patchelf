from paired import *
import runpy
q=g/'operation-retention/original-load-tail/installed-unload/prewrite'
w=d/'live';w.mkdir();before=load(o/'selected-soname.json.gz');cands=load(d/'focus30.json')[:14];request='$ORIGIN/../lib/long-directory-name'
for f,b in [(q/'SelectorClient.c','by-name'),(q.parent/'unload.c','unload')]:
 sp.run(['cc','-O2',f,'-ldl','-o',w/b],check=True)
debug=runpy.run_path(str(q/'replay.py'))['debuglink']
def run(cmd):
 z=sp.run(cmd,capture_output=True,timeout=15);return [z.returncode,z.stdout.decode(),z.stderr.decode()]
rows=[]
for i,rec in enumerate(cands):
 n=rec['source'];src=d/'produced/src'/n
 if n not in ('cap128','cap256','cap257','libz.so.1.3.src','gap-zero','gap-even','gap-odd'):continue
 orig=src.read_bytes();sf=w/('selected-'+n);ss=run([selected,'--set-soname',request,'--output',sf,src]);assert ss[0]==before[n]['exit'] and h(sf.read_bytes())==before[n]['output']
 for tag,f in [('original',src),('selected',sf),('candidate',d/f'produced/native-{i}')]:
  meta=sp.check_output(['readelf','-Wd',f],text=True)
  rows.append(dict(name=n,tag=tag,input=h(f.read_bytes()),unload=run([w/'unload',f]),byName=run([w/'by-name',f,request]) if tag!='original' else None,
   holdsDebug=debug(orig)==debug(f.read_bytes()),soname=[line.strip() for line in meta.splitlines() if '(SONAME)' in line]))
put('soname-lifecycle.json.gz',rows)
print([(a['name'],a['tag'],a['unload'][0:2],a['byName']and a['byName'][:2]) for a in rows])
