import json,os,subprocess as sp,tempfile,hashlib
from pathlib import Path
d=Path(__file__).resolve().parent;e={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}|dict(LEAN_PATH=str(d/'upper'));lean=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean';out=[]
def run(cmd):p=sp.run(cmd,env=e,capture_output=True);return [p.returncode,p.stdout.decode(),p.stderr.decode()]
for i in [24,25]:
 r=json.loads((d/f'row-{i:02d}.json').read_text());src=Path(r['path'])
 with tempfile.TemporaryDirectory(dir=d) as temp:
  t=Path(temp);(t/'bin').mkdir();(t/'lib').mkdir();(t/'lib/libtinfow.so.6').symlink_to(src.parent.parent/'lib/libtinfow.so.6');provider=t/'bin/libaudit917.so';provider.hardlink_to(d/'libaudit917.so');target=t/'bin/new'
  assert run([lean,'--run',d/'MainOnly.lean','--add-needed','$ORIGIN/libaudit917.so','--output',target,src])[0]==0
  assert hashlib.sha256(target.read_bytes()).hexdigest()==r['editors']['new']['sha']
  row=[i,run([src,'-V']),run([target,'-V'])];provider.unlink();row.append(run([target,'-V']));out.append(row)
(d/'executables-package.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
