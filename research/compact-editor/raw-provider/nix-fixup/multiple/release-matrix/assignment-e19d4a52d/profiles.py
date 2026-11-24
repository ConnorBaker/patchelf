"""Run only the earlier five allowlists on an already prepared fixture archive."""
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
import sys

here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
def fetch(spec):
    b=subprocess.check_output(['git','-C',repo,'show',spec['commit']+':'+spec['file']])
    assert hashlib.sha256(b).hexdigest()==spec['sha256']
    return b

def main(stage):
    with gzip.open(here.parent/'name-ae6211e82/stock.json.gz') as f: old=json.load(f)
    names=fetch(old['stock']['ordinary_list']).decode().splitlines()
    runner=fetch(old['stock']['runner'])
    lists={'fixed':names,'zsh':names,'placement':old['placement']['allowlist'],
           'additional':old['additional_packaging']['allowlist'],'notes':old['legacy_note_packages']['allowlist']}
    assert set().union(*map(set,lists.values()))=={s for s,v in old['fixed_verdicts_by_script']['candidate'].items() if v!='UNVERIFIED'}
    assert len(names)==48 and sum(map(len,lists.values()))==110
    (stage/'profiles.json').write_text(json.dumps(lists))
    for profile,names in lists.items():
        d=stage/'scripts'/profile;d.mkdir(parents=True)
        py=d/'ordinary.py';py.write_bytes(runner)
        (d/'ordinary-scripts.txt').write_text('\n'.join(names)+'\n')
        subprocess.run([sys.executable,'-B',py,stage,repo,profile,stage/'candidate',stage/'selected',stage/'reference'],check=True)

if __name__=='__main__':main(Path(sys.argv[1]).resolve())
