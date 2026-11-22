"""Replay public 2607 FORCE commands against the exact packaged ELF inputs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here=Path(__file__).resolve().parent
def sha(b):
    return hashlib.sha256(b).hexdigest()

def replay(sdk, prefix, scanner):
    records=json.load(gzip.open(here/'results.json.gz'))
    with tempfile.TemporaryDirectory(prefix='version-defined-pool-') as name:
        work=Path(name)
        (work/'trial').mkdir()
        (work/'trial/lib').symlink_to(prefix,target_is_directory=True)
        for n in ['Negative.lean','Read.lean','Conflict.lean','role-client.c']:
            shutil.copyfile(here/n,work/n)
        (work/'Public.lean').write_text('import Patchelf.Main\n')
        sources={}
        env=dict(os.environ,LEAN_PATH=str(prefix))
        with tarfile.open(here/'subjects.tar.xz') as files:
            for item in files:
                data=files.extractfile(item).read()
                assert sha(data)==records['exactFiles'][item.name]
                idx,tag=item.name.split('/')
                output=work/(idx+'-'+tag)
                output.write_bytes(data)
                if tag=='src':
                    sources[idx]=str(output)
        (work/'cases.json').write_text(json.dumps(sources))
        for i,path in sources.items():
            dst=work/(i+'.public')
            argv=[sdk/'lean','--run',work/'Public.lean','--force-rpath','--set-rpath','$ORIGIN/../lib','--output',dst,path]
            subprocess.run(argv,env=env,check=True)
            assert sha(dst.read_bytes())==records['exactFiles'][i+'/candidate']
            for label in ['selected','upstream','candidate']:
                out=dst if label=='candidate' else work/(i+'-'+label)
                r=subprocess.check_output([sdk/'lean','--run',here/'Read.lean',path,out],env=env,text=True)
                actual=dict(line.split('=',1) for line in r.strip().splitlines())
                assert actual==records['read'][i]['masked' if label=='candidate' else label]
        subprocess.run([sys.executable,here/'client.py',work],check=True)
        clients=json.loads((work/'clients.json').read_bytes())
        for i,members in clients.items():
            for subject,obs in members.items():
                for field in ['exit','loadExit','process','subjectResolvedInsideRelocatedPackage']:
                    assert obs[field]==records['clients'][i][subject][field]
        for test in ['adverse','debug']+(['dead'] if scanner else []):
            if test=='dead':
                (work/'scanner').symlink_to(scanner)
            subprocess.run([sys.executable,here/(test+'.py'),work,sdk],check=True)
            actual=json.loads((work/(test+'.json')).read_bytes())
            assert actual==records[test],test
        return {'fourPublicCommandHashes':'matched','relocationAndVersionConsumers':'matched',
                'debugAndOverlapControls':'matched','nixReferenceControls':bool(scanner)}
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk',type=Path)
    ap.add_argument('candidate_prefix',type=Path)
    ap.add_argument('--scanner',type=Path)
    args=ap.parse_args()
    print(json.dumps(replay(args.sdk.resolve(),args.candidate_prefix.resolve(),args.scanner.resolve() if args.scanner else None)))
