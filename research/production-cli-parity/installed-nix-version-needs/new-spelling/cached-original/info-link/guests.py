from pathlib import Path
import gzip,json,shutil,subprocess,sys
g,meta,scanner=map(Path,sys.argv[1:]);sys.path.insert(0,str(meta/'new-spelling'));from client import native
s=json.loads(gzip.decompress((meta/'requests.json.gz').read_bytes()))['sources']; src=s['lib']; provider=Path(src['provider']);trg=provider.relative_to('/nix/store').parts[0]
ans={}
for n in ['above','prog-equal','opaque']:
 if not (g/(n+'.status')).exists() or (g/(n+'.status')).read_text().strip()!='0':continue
 w=g/(n+'-guest');w.mkdir(exist_ok=True);(w/'providers').mkdir(exist_ok=True);pr=w/'providers'/provider.name
 if not pr.exists():pr.symlink_to(provider)
 f=w/Path(src['path']).name;shutil.copyfile(g/(n+'.public'),f);f.chmod(0o755)
 ans[n]=dict(guest=native(f,'lib',provider,Path(s['cli']['path'])),raw=f.read_bytes().count(trg[:32].encode()),scanner=subprocess.check_output([scanner,f,trg],text=True).splitlines(),section=subprocess.check_output([g/'read',f],text=True).strip())
print(json.dumps(ans,indent=2))
