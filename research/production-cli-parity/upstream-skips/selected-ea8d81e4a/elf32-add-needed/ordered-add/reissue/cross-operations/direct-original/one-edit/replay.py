"""Fresh b69-to-6d-to-912 source-reverse, original checker proofs, and finite mismatch control."""
import argparse
import io
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
p=argparse.ArgumentParser(description=__doc__)
for arg in ('repo','b69','sdk','parent-inventory'):
    p.add_argument('--'+arg,required=True,type=Path)
a=p.parse_args()
repo,donor,sdk,inv=map(Path.resolve,(a.repo,a.b69,a.sdk,a.parent_inventory))
pack=Path(__file__).resolve().parent
revs={'compatibility':'6d2e8be96b14d2526e8dc75e4c3b073b15747dcd',
      'canonical':'912e9c71f720acba80fd6ded84fa51b76ca7d18b'}
env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'])
def git_data(o):
    return subprocess.check_output(['git','-C',repo,'show',o])
with tempfile.TemporaryDirectory() as temp:
    t=Path(temp)
    src='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/reissue/cross-operations/direct-original/index-preference/inputs-outputs.tar.gz'
    with tarfile.open(fileobj=io.BytesIO(git_data('309d0736:'+src)), mode='r:gz') as f:
        (t/'witnessed').write_bytes(f.extractfile('witnessed').read())
    for label,rev in revs.items():
        here=t/label
        product=here/'product'
        proofs=here/'proofs'
        proofs.mkdir(parents=True)
        (here/'version').write_bytes(git_data(rev+':version'))
        subprocess.run(['python3',pack/'reverse.py',donor,product,repo,sdk,inv,rev],check=True)
        assert (here/'product.gz').read_bytes()==(pack/label/'product.gz').read_bytes()
        for name, parent in [('TaggedLaws.lean',pack),('Mismatch.lean',pack),('PublicAction.lean',pack/label)]:
            shutil.copy(parent/name,proofs/name)
        subprocess.run(['python3',pack/label/'make_former.py',repo],cwd=proofs,check=True)
        env['LEAN_PATH']=str(proofs)+':'+str(product)
        for module in ['TaggedLaws','Former','PublicAction']:
            subprocess.run([sdk/'lean','-j1','-DmaxHeartbeats=200000','-DwarningAsError=true',
                            '-o',module+'.olean',module+'.lean'],env=env,cwd=proofs,check=True)
        subprocess.run([sdk/'leanchecker','PublicAction'],cwd=proofs,env=env,check=True)
        output=subprocess.check_output([sdk/'lean','--run','Mismatch.lean',t/'witnessed'],env=env,cwd=proofs)
        assert output==(pack/label/'mismatch.log').read_bytes()
        donor=product
        inv=here/'product.gz'
