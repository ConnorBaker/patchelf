import os,pathlib,json,gzip,hashlib,subprocess,collections,time
O=pathlib.Path(__file__).parent;R=pathlib.Path('/home/connorbaker/Packages/patchelf-lean-rebased');B=R/'research';start=time.time()
sha=lambda p:hashlib.file_digest(open(p,'rb'),'sha256').hexdigest()
a=json.loads((O/'audit.json').read_text());rows=json.load(gzip.open(O/'artifacts.json.gz','rt'))
preservation=json.loads((O/'preservation.json').read_text());assert sha(O/'exact-generated-and-source.tar.zst')==preservation['archive_sha256']
tracked=set(subprocess.check_output(['git','-C',str(R),'ls-files','-z']).decode().split('\0'))
# Preserve all tracked bytes and each original source/receipt digest.
tracked_hash={p:sha(R/p)for p in tracked if p.startswith('research/')and(R/p).is_file()and not(R/p).is_symlink()}
with gzip.open(O/'tracked-before.json.gz','wt')as f:json.dump(tracked_hash,f)
certs={x['proof']['record']:x['proof']for x in rows if x['eligible']}
for e in certs.values():
 assert sha(e['source'])==e['source_sha256'],e
 j=json.load(open(e['record']));assert j['compile_exit']==0 and j.get('command'),e
# Fresh all-root incoming links; never retire a tracked symbolic link's target.
links=[];roots=[pathlib.Path('/dev/shm'),R,pathlib.Path('/home/connorbaker/.cache/patchelf-research')]+[p for p in pathlib.Path('/tmp').iterdir()if p.name.startswith(('patchelf','root-','interp-'))and p.is_dir()and not p.is_symlink()]
for base in roots:
 for d,ds,fs in os.walk(base,followlinks=False):
  ds[:]=[n for n in ds if n not in ['.git','node_modules']]
  for n in ds+fs:
   p=pathlib.Path(d)/n
   if not p.is_symlink():continue
   try:t=p.resolve()
   except Exception:continue
   if str(t).startswith(str(B)+'/'):links.append((p,t))
protected=[str(t)for p,t in links if not str(p).startswith(str(B)+'/')or str(p.relative_to(R))in tracked]
process=[]
for p in pathlib.Path('/proc').iterdir():
 if not p.name.isdigit()or int(p.name)==os.getpid():continue
 try:
  for n in ['cmdline','environ','maps']:
   if str(B).encode()in(p/n).read_bytes():process.append((p.name,n))
  for q in [p/'cwd',p/'exe',*list((p/'fd').iterdir())]:
   try:v=os.readlink(q)
   except OSError:continue
   if str(B)in v:process.append((p.name,str(q),v))
 except OSError:continue
assert not process,process
eligible=[];newholds=[]
for x in rows:
 if not x['eligible']:continue
 p=pathlib.Path(x['path']);s=p.lstat()
 if str(p.relative_to(R))in tracked or any(str(p)==t or str(p).startswith(t+'/')for t in protected):newholds.append(x);continue
 assert not p.is_symlink()and s.st_size==x['size']and s.st_mtime_ns==x['mtime_ns'],p
 eligible.append(x)
with gzip.open(O/'deletion-plan.json.gz','wt')as f:json.dump(eligible,f)
removed=set()
for x in eligible:
 pathlib.Path(x['path']).unlink();removed.add(x['path'])
# Untracked generated .olean links exclusively to just-retired build facets.
linkrows=[]
for p,t in links:
 if str(t)in removed and str(p).startswith(str(B)+'/')and str(p.relative_to(R))not in tracked and p.name.endswith('.olean')and p.is_symlink():
  linkrows.append({'path':str(p),'target':str(t),'allocated':p.lstat().st_blocks*512});p.unlink()
for p,h in tracked_hash.items():assert sha(R/p)==h,p
for e in certs.values():assert sha(e['source'])==e['source_sha256']and pathlib.Path(e['record']).is_file(),e
receipt={'utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'scope':'only untracked source-bound completed Lean .olean products and their untracked internal .olean links; all source/receipt/log/ELF retained','removed_regular_files':len(eligible),'removed_symbolic_links':len(linkrows),'whole_directories_removed':0,'allocated_removed':sum(x['allocated']for x in eligible)+sum(x['allocated']for x in linkrows),'new_live_holds':len(newholds),'original_unclassified_holds':a['holds_files'],'original_unclassified_allocated':a['holds_allocated'],'tracked_regular_files_unchanged':len(tracked_hash),'verified_preserved_compile_source_certificates':len(certs),'process_refs':process,'protected_incoming_links':protected,'seconds':time.time()-start,'exact_archive':preservation,'transitive_record_audit':json.loads((O/'transitive-record-audit.json').read_text())}
(O/'retirement.json').write_text(json.dumps(receipt,indent=2)+'\n')
with gzip.open(O/'removed-links.json.gz','wt')as f:json.dump(linkrows,f)
print(json.dumps(receipt,indent=2))
