import pathlib,json,gzip,hashlib,subprocess,tarfile,os,io
O=pathlib.Path(__file__).parent;B=pathlib.Path('/home/connorbaker/Packages/patchelf-lean-rebased/research')
sha=lambda p:hashlib.file_digest(open(p,'rb'),'sha256').hexdigest()
r=json.load(gzip.open(O/'artifacts.json.gz','rt'));u={x['sha256']:x for x in r if x['eligible']};entries={};manifest={'artifact_hashes':{},'source_hashes':{},'compile_records':{}}
for h,x in u.items():
 p=pathlib.Path(x['path']);assert sha(p)==h
 n=f'artifacts/{h}.olean';entries[n]=p;manifest['artifact_hashes'][h]=n
 e=x['proof'];p=pathlib.Path(e['record']);h=sha(p);n=f'records/{h}.json';entries[n]=p;manifest['compile_records'][h]=str(p)
for p in B.rglob('*.lean'):
 if p.is_symlink()or not p.is_file():continue
 h=sha(p);n=f'sources/{h}.lean';entries.setdefault(n,p);manifest['source_hashes'].setdefault(h,str(p))
p=subprocess.Popen(['zstd','-q','-T1','-3','-o',str(O/'exact-generated-and-source.tar.zst.partial')],stdin=subprocess.PIPE)
with tarfile.open(fileobj=p.stdin,mode='w|')as t:
 for n,f in sorted(entries.items()):
  i=tarfile.TarInfo(n);i.size=f.stat().st_size;i.mode=0o644
  with f.open('rb')as z:t.addfile(i,z)
 data=json.dumps(manifest,sort_keys=True).encode();i=tarfile.TarInfo('manifest.json');i.size=len(data);t.addfile(i,io.BytesIO(data))
p.stdin.close();assert p.wait()==0
q=subprocess.Popen(['zstd','-q','-dc',str(O/'exact-generated-and-source.tar.zst.partial')],stdout=subprocess.PIPE)
verified=0
with tarfile.open(fileobj=q.stdout,mode='r|')as t:
 for i in t:
  f=t.extractfile(i)
  if i.name=='manifest.json':assert json.load(f)==manifest;continue
  h=hashlib.file_digest(f,'sha256').hexdigest();assert h==pathlib.Path(i.name).stem,(i.name,h);verified+=1
assert q.wait()==0
os.rename(O/'exact-generated-and-source.tar.zst.partial',O/'exact-generated-and-source.tar.zst')
receipt={'archive_sha256':sha(O/'exact-generated-and-source.tar.zst'),'archive_bytes':(O/'exact-generated-and-source.tar.zst').stat().st_size,'exact_unique_artifacts':len(u),'all_unique_research_sources':len(manifest['source_hashes']),'records':len(manifest['compile_records']),'verified_members':verified}
(O/'preservation.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt)
