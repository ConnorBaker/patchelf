from pathlib import Path
import gzip, json, struct, subprocess, sys, os, hashlib
q,editor,upstream,observer=map(lambda v: Path(v).resolve(),sys.argv[1:])
q.mkdir()
d=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(d))
from client import native
meta=json.loads(gzip.decompress((d.parent/'requests.json.gz').read_bytes()))['sources']['cli']
source=Path(meta['path']);before=source.read_bytes();b=bytearray(before);ph,sh=struct.unpack_from('<QQ',b,32)
psz,pn,ssz,sn=struct.unpack_from('<4H',b,54)
programs=[struct.unpack_from('<II6Q',b,ph+psz*i) for i in range(pn)]
sections=[struct.unpack_from('<II4QII2Q',b,sh+ssz*i) for i in range(sn)]
covered=[(0,64),(ph,ph+pn*psz),(sh,sh+sn*ssz)]+[(s[4],s[4]+s[5]) for s in sections if s[1]!=8 and s[5]]+[(p[2],p[2]+p[5]) for p in programs if p[0]!=1 and p[5]]
pos=next(i for p in programs if p[0]==1 and p[1]==4 for i in range(p[2],p[2]+p[5]) if all(i<a or i>=z for a,z in covered) and b[i]==0)
assert before[pos] == 0
b[pos]=0xa5; src=q/'marked';src.write_bytes(b);src.chmod(0o755)
provider=Path(meta['provider']);request=':'.join('$ORIGIN/providers' if v==str(provider.parent) else v for v in meta['declared']['path'].split(':'))
rows=[]
for label,exe in [('ordinary',editor),('upstream',upstream)]:
 folder=q/label;folder.mkdir();(folder/'providers').mkdir();(folder/'providers'/provider.name).symlink_to(provider)
 out=folder/'nix'; cmd=subprocess.run([exe,'--set-rpath',request,'--output',out,src],capture_output=True,text=True)
 r=dict(editor=label,status=cmd.returncode,stderr=cmd.stderr)
 if cmd.returncode==0:
  out.chmod(0o755)
  emitted=out.read_bytes();r.update(length=len(emitted),byte=emitted[pos],digest=hashlib.sha256(emitted).hexdigest(),native=native(out,'cli',provider,source))
 rows.append(r)
clients = []
for name in ('marked', 'ordinary/nix', 'upstream/nix'):
 file = q/name
 env = dict(os.environ)
 for key in ('LD_LIBRARY_PATH', 'LD_AUDIT', 'LD_DEBUG', 'NIX_CONFIG', 'NIX_REMOTE', 'NIX_PATH'):
  env.pop(key, None)
 env.update(ELF_OBSERVED_FILE_OFFSET=str(pos), LD_PRELOAD=str(observer), HOME=str(q),
            NIX_USER_CONF_FILES='/dev/null', NIX_CONF_DIR=str(q/'no-conf'))
 run = subprocess.run([file, '--extra-experimental-features', 'nix-command', '--offline', '--store',
                       'dummy://', 'store', 'info', '--json'], capture_output=True, text=True, env=env, check=True)
 observed = [int(line.split('=')[1]) for line in run.stderr.splitlines() if line.startswith('main-loaded-byte=')]
 assert observed == [file.read_bytes()[pos]]
 clients.append(dict(file=name, observed=observed, store=json.loads(run.stdout)))
print(json.dumps(dict(pos=pos, original_byte=before[pos], source_byte=b[pos],
                      source_digest=hashlib.sha256(b).hexdigest(), rows=rows, runtime=clients),indent=2))
