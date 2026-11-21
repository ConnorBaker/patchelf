"""Recover exact inputs by applying the recorded changes to the original MIPS cached package."""
import argparse,gzip,hashlib,json,subprocess
from pathlib import Path
BASE='64755bf5a:research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/role-transport/cpp-cache.gz'
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',required=True,type=Path)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--capture',type=Path)
    p.add_argument('names',nargs='*')
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    base=gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show',BASE]))
    manifest=Path(__file__).with_name('fixtures.json')
    sha=lambda b:hashlib.sha256(b).hexdigest()
    if a.capture:
        records={}
        for n in a.names:
            actual=(a.capture/n).read_bytes()
            assert len(actual)==len(base),(n,len(actual),len(base))
            records[n]={'sha256':sha(actual),'edits':[[i,b]for i,b in enumerate(actual)if b!=base[i]]}
        manifest.write_text(json.dumps(records,indent=2)+'\n')
    for n,r in json.loads(manifest.read_text()).items():
        assert not Path(n).is_absolute() and '..' not in Path(n).parts
        b=bytearray(base)
        for pos,val in r['edits']:b[pos]=val
        assert sha(b)==r['sha256']
        out=a.out/n;out.parent.mkdir(exist_ok=True,parents=True);out.write_bytes(b)
if __name__=='__main__':main()
