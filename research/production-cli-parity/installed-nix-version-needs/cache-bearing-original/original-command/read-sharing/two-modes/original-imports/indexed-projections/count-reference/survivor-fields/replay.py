"""Restore one coherent subset and automatically retire it, including on failure."""
from pathlib import Path
import argparse,hashlib,io,os,struct,subprocess,tarfile,tempfile
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);a=p.parse_args();repo=a.repo.resolve();sdk=a.sdk.resolve();packet=Path(__file__).resolve().parent
root='research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command/read-sharing/two-modes/original-imports/'
def show(pin,path):return subprocess.check_output(['git','-C',repo,'show',pin+':'+path])
b=show('68f5b15c6',root+'linked-reader-d161.tar.gz');assert hashlib.sha256(b).hexdigest()=='be4f928e3eb786953581501063001cee3b27ca45753b565c6f1d6c0d5ff1e85f'
s=tarfile.open(fileobj=io.BytesIO(b)).extractfile('section-success-d161/rehydrate-subset.py').read().decode().replace("select('CrossVersionSections')\nselect('FinalVersions')","select('OriginalGeometry')\nselect('CacheProjection')").replace('"ErasedVersionSections"','"OriginalGeometry"')
with tempfile.TemporaryDirectory(prefix='survivor-field-replay-') as d:
 w=Path(d);(w/'recover.py').write_text(s);subprocess.run(['python3',str(w/'recover.py'),'--repo',str(repo),'--sdk',str(sdk),'--work',str(w/'base')],check=True)
 env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(w)+':'+str(w/'base/lib'))
 (w/'LayoutTransfer.lean').write_bytes(show('ffbf08e6',root+'indexed-projections/count-reference/assignments/LayoutTransfer.lean'))
 for n in ['LayoutTransfer','CompactFields','SymbolMember','SectionCapture','AssignCapture','FieldControls']:
  if n!='LayoutTransfer':(w/(n+'.lean')).write_bytes((packet/(n+'.lean')).read_bytes())
  subprocess.run([str(sdk/'bin/lean'),'-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=w,env=env,check=True)
 subprocess.run([str(sdk/'bin/leanchecker'),'AssignCapture'],cwd=w,env=env,check=True)
 (w/'fixtures.py').write_bytes(show('153ae3e3',root+'indexed-projections/count-reference/fixtures.py'));(w/'fixtures').mkdir();subprocess.run(['python3',str(w/'fixtures.py'),str(w/'fixtures'),str(repo)],check=True)
 data=bytearray((w/'fixtures/count').read_bytes());sh=struct.unpack_from('<Q',data,40)[0];n=struct.unpack_from('<H',data,60)[0];assert struct.unpack_from('<I',data,sh+(n-1)*64+4)[0]==3;struct.pack_into('<I',data,sh+2*64+40,n-1);(w/'fixtures/ranked').write_bytes(data)
 subprocess.run([str(sdk/'bin/lean'),'--run','FieldControls.lean',*[str(w/'fixtures'/n)for n in ['count','flagged','wrong-kind','ranked']]],cwd=w,env=env,check=True)
print('Exact assignment-membership proof and four controls passed; scratch removed.')
