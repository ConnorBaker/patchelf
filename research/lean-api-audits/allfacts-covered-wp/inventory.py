import pathlib,json,re,hashlib
r=pathlib.Path.cwd();d=pathlib.Path('/tmp/patchelf-source-domain-LfgGO2yQ');sdk=pathlib.Path('/tmp/patchelf-shrink-private-sdk/lean-4.29.1-linux_aarch64/src/lean');base=json.load(open('/tmp/f213-lean-reader-XNS3lLib/closure.json'))
def strip(t):
 out=[];i=0;depth=0;string=False
 while i<len(t):
  c=t[i:i+2]
  if depth:
   if c=='/-':depth+=1;i+=2
   elif c=='-/':depth-=1;i+=2
   else:out.append('\n' if t[i]=='\n' else ' ');i+=1
  elif string:
   if t[i]=='\\':i+=2
   elif t[i]=='"':string=False;i+=1
   else:out.append('\n' if t[i]=='\n' else ' ');i+=1
  elif c=='/-':depth=1;i+=2
  elif c=='--':
   j=t.find('\n',i);i=len(t) if j<0 else j
  elif t[i]=='"':string=True;i+=1
  else:out.append(t[i]);i+=1
 return ''.join(out)
def imports(t):
 t=strip(t)
 return [m for line in t.splitlines() if (q:=re.match(r'(?:(?:public|meta)\s+)*import\s+(.+)',line)) for m in q.group(1).split() if re.fullmatch(r'[A-Za-z_][\w.]*',m) and m != 'all']
def graph(roots):
 project={};sd=set();todo=list(roots)
 while todo:
  m=todo.pop()
  if m in project:continue
  p=next((p for dr in [r,d/'general',d] if (p:=dr/(m.replace('.','/')+'.lean')).exists()),None)
  if p:
   t=p.read_text();project[m]={'physical':len(t.splitlines()),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}; todo+=imports(t)
  elif m in base:
   v=base[m];project[m]={'physical':v['physical'],'sha256':v['sourceSha']};todo+=list(v['direct']);sd.update(k.removeprefix('lib/lean/').removesuffix('.olean').replace('/','.') for k in v['sdk'])
  else:sd.add(m)
 todo=list(sd);seen={};missing=[]
 while todo:
  m=todo.pop()
  if m in seen:continue
  p=sdk/(m.replace('.','/')+'.lean')
  if not p.exists():missing.append(m);continue
  t=p.read_text();seen[m]=len(t.splitlines());todo+=imports(t)
 return {'project':project,'sdk':seen,'missing':sorted(set(missing))}
a=graph(['Baseline']);b=graph(['DirectAdapters']);c=graph(['WPAdapters']);z={}
for n,g in [('baseline',a),('direct',b),('wp',c)]:z[n]={'project_modules':len(g['project']),'project_physical':sum(q['physical'] for q in g['project'].values()),'sdk_modules':len(g['sdk']),'sdk_physical':sum(g['sdk'].values()),'missing':g['missing']}
z['wp_extra_sdk_modules']=sorted(set(c['sdk'])-set(a['sdk']));z['wp_extra_sdk_physical']=sum(c['sdk'][k] for k in z['wp_extra_sdk_modules']);z['method']='Project actual prior closure metadata + same source general leaves. SDK source import traversal; source inventory, not fresh artifact binding audit.'
(r/'cost.json').write_text(json.dumps(z,indent=2)+'\n');print(json.dumps(z))
