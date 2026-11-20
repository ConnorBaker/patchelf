import gzip,json,sys,subprocess as sp,tarfile,urllib.request,shutil,hashlib
from pathlib import Path
D=Path(__file__).parent; r=Path(sys.argv[1]).resolve(); p=r/'research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command'; q=p/'read-sharing/two-modes'; z=q/'original-imports'; src=D/'src'
get=lambda f:json.loads(gzip.decompress(f.read_bytes()))
m=get(z/'ledger.json.gz'); t=get(q/'closure.json.gz'); blobs=get(p/'read-sharing/source-blobs.json.gz');routes=get(p/'source-routes.json.gz')
def path(n):return Path(*n.split('.')).with_suffix('.lean')
def digest(data):return hashlib.sha256(data).hexdigest()
with tarfile.open(q/'default-sources.tar.gz') as defs,tarfile.open(p/'read-sharing/unmerged-sources.tar.gz') as det:
 for n,row in m.items():
  dest=src/path(n);dest.parent.mkdir(exist_ok=True,parents=True)
  if n=='ImportTotal': data=(z/'ImportTotal.lean').read_bytes()
  else:
   a=t[n];kind=a['source']
   if kind=='default-source':data=defs.extractfile(n+'.lean').read()
   elif kind=='parent': data=(p/'read-sharing/src'/path(n)).read_bytes()
   elif kind in ('baseline','rebuild-baseline'):
    if n in blobs:data=sp.run(['git','-C',r,'cat-file','blob',blobs[n]],capture_output=True).stdout
    else:data=b''
    if digest(data)!=a['sha']:
     rev,f=routes[n]
     if rev=='external-Cli-package':data=urllib.request.urlopen('https://raw.githubusercontent.com/leanprover/lean4-cli/7802da01beb530bf051ab657443f9cd9bc3e1a29/'+f,timeout=30).read()
     elif rev=='packet':data=(p/f).read_bytes()
     else:data=det.extractfile(n+'.lean').read()
   else:data=(q/'src'/path(n)).read_bytes()
   assert digest(data)==a['sha'],n
  dest.write_bytes(data)
for f in [q/'note-geometry/candidate.patch',q/'joined-license/selected.patch',z/'selected.patch']:
 sp.run(['patch','-s','-i',f],check=True,cwd=src)
for n,row in m.items():assert digest((src/path(n)).read_bytes())==row['source'],n
(D/'version').write_bytes((r/'version').read_bytes());print('371 source hashes verified',flush=True)
