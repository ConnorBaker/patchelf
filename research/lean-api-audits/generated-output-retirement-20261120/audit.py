import os,pathlib,json,gzip,hashlib,subprocess,collections,time
R=pathlib.Path('/home/connorbaker/Packages/patchelf-lean-rebased');B=R/'research';O=pathlib.Path(__file__).parent
sha=lambda p:hashlib.file_digest(open(p,'rb'),'sha256').hexdigest()
tracked=set(subprocess.check_output(['git','-C',str(R),'ls-files','-z']).decode().split('\0'))
files=[];syms=[];sources={};jsons=[];stats=collections.defaultdict(lambda:[0,0])
for d,ds,fs in os.walk(B,followlinks=False):
 for n in fs:
  p=pathlib.Path(d)/n;s=p.lstat();rel=str(p.relative_to(R));kind='tracked'if rel in tracked else 'untracked';stats[kind][0]+=1;stats[kind][1]+=s.st_blocks*512
  if p.is_symlink():syms.append(p);continue
  if n.endswith('.lean'):sources.setdefault(sha(p),str(p))
  if n.endswith('.json'):jsons.append(p)
  if n.endswith('.olean')and rel not in tracked:files.append((p,s))
proofs={}
for p in jsons:
 try:j=json.loads(p.read_text())
 except Exception:continue
 if not isinstance(j,dict):continue
 h=j.get('artifact_sha256');s=j.get('source_sha256')
 if h and s in sources and j.get('compile_exit')==0 and j.get('command'):
  proofs[h]={'record':str(p),'source':sources[s],'source_sha256':s,'compile_exit':0}
links=[]
roots=[pathlib.Path('/dev/shm'),R,pathlib.Path('/home/connorbaker/.cache/patchelf-research')]+[p for p in pathlib.Path('/tmp').iterdir()if p.name.startswith(('patchelf','root-','interp-'))and p.is_dir()and not p.is_symlink()]
for base in roots:
 for d,ds,fs in os.walk(base,followlinks=False):
  ds[:]=[x for x in ds if x not in ['.git','node_modules']]
  for n in ds+fs:
   p=pathlib.Path(d)/n
   if not p.is_symlink():continue
   try:t=p.resolve()
   except Exception:continue
   if str(t).startswith(str(B)+'/'):links.append({'path':str(p),'target':str(t),'external':not str(p).startswith(str(B)+'/')})
process=[]
for proc in pathlib.Path('/proc').iterdir():
 if not proc.name.isdigit():continue
 try:
  cmd=(proc/'cmdline').read_bytes().replace(b'\0',b' ').decode(errors='replace')
  env=(proc/'environ').read_bytes().replace(b'\0',b' ').decode(errors='replace')
  if str(B)in cmd or str(B)in env:process.append({'pid':proc.name,'kind':'cmd_or_env','value':cmd[:1000]})
  for x in [proc/'cwd',proc/'exe',*list((proc/'fd').iterdir())]:
   try:t=os.readlink(x)
   except OSError:continue
   if str(B)in t:process.append({'pid':proc.name,'kind':'open','value':t})
 except (OSError,PermissionError):continue
external=[x['target']for x in links if x['external']]
rows=[]
for p,s in files:
 h=sha(p);e=proofs.get(h)
 held=[x for x in external if str(p)==x or str(p).startswith(x+'/')]
 rows.append({'path':str(p),'sha256':h,'allocated':s.st_blocks*512,'size':s.st_size,'mtime_ns':s.st_mtime_ns,'proof':e,'external_links':held,'eligible':bool(e)and not held})
with gzip.open(O/'artifacts.json.gz','wt')as f:json.dump(rows,f)
summary={'before':dict(stats),'artifact_files':len(rows),'terminal_proof_hashes':len(proofs),'eligible_files':sum(x['eligible']for x in rows),'eligible_allocated':sum(x['allocated']for x in rows if x['eligible']),'holds_files':sum(not x['eligible']for x in rows),'holds_allocated':sum(x['allocated']for x in rows if not x['eligible']),'inbound_links':links,'process_references':process,'source_hashes':len(sources)}
(O/'audit.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({k:v for k,v in summary.items()if k not in ['inbound_links','process_references']},indent=2));print('externallinks',sum(x['external']for x in links),'processrefs',len(process))
