"""Replay eight real flags on the joined Main, including the four suite clients."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

here=Path(__file__).resolve().parent
active=here.parents[1]/'original-load-tail/installed-unload/prewrite/combined-49b/suite'
def run(repo,sdk,prefix,native):
    goal=json.load(gzip.open(here/'joint-comparison.json.gz'))['direct']
    cases=json.loads((active/'first-failures.json').read_bytes())
    env=dict(os.environ,LEAN_PATH=str(prefix))
    with tempfile.TemporaryDirectory(prefix='joined-defined-pool-') as name:
        work=Path(name)
        main=work/'Public.lean'
        main.write_text('import Patchelf.Main\n')
        def command(source,output,args):
            output.write_bytes(b'sentinel')
            subprocess.run([sdk/'lean','--run',main,*args,'--output',output,source],env=env,check=True)
            return hashlib.sha256(output.read_bytes()).hexdigest()
        with tarfile.open(here/'subjects.tar.xz') as fixture:
            for index in ['12','36','37','40']:
                source=work/(index+'-src')
                source.write_bytes(fixture.extractfile(index+'/src').read())
                assert command(source,work/(index+'-out'),['--force-rpath','--set-rpath','$ORIGIN/../lib'])==goal[index]['sha']
        for case,record in cases.items():
            at=work/'first'/case
            at.mkdir(parents=True)
            source=at/'source'
            source.write_bytes(gzip.decompress((active/(case+'.elf.gz')).read_bytes()))
            (at/'record.json').write_text(json.dumps(record))
            assert hashlib.sha256(source.read_bytes()).hexdigest()==record['source']
            assert command(source,at/'both',record['argv'][:-3])==goal[case]['sha']
        report=subprocess.check_output([sys.executable,active/'strict-alternatives/check-suite.py',repo,native],cwd=work,text=True)
        assert report==goal['earlierConsumers']
        fresh=work/'Fresh.lean'
        fresh.write_text((active/'strict-alternatives/Reads.lean').read_text().replace('dir++"/output"','dir++"/both"'))
        reads=subprocess.check_output([sdk/'lean','--run',fresh,*['first/'+n for n in cases]],cwd=work,env=env,text=True)
        assert reads==goal['freshReads']
        print('All eight full output hashes, four suite consumers, and two original-mode reads per suite input matched.')
if __name__=='__main__':
    run(*[Path(x).resolve() for x in sys.argv[1:]])
