"""Reapply the original bound Main verifier to the selected source and proof."""
import subprocess, sys, tempfile
from pathlib import Path
product='0586bae67f4378b63edc0dc24d7ce4288f679242'
prior='b3161f4f3427251bb10bb3b412d6a84dc3464841'
here=Path(__file__).resolve().parent
root=here.parent
old=subprocess.check_output(['git','-C',sys.argv[sys.argv.index('--repo')+1],'show',prior+':lean/Patchelf/CLI/Flags.lean']).decode()
law=(here/'Law.lean').read_text()
oldObserver=old.split('def mipsModePublication ')[1].split('def publishedMipsRoles')[0]
oldCaller=old.split('def publishedMipsRoles ')[1].split('def publishPathFile')[0]
assert 'private def previous '+oldObserver in law
assert 'private def previousCaller '+oldCaller.replace('mipsModePublication','previous') in law
with tempfile.TemporaryDirectory() as d:
    t=Path(d)
    verify=(root/'verify.py').read_text()
    assert verify.count(prior)==1
    (t/'verify.py').write_text(verify.replace(prior,product))
    (t/'Law.lean').symlink_to(here/'Law.lean')
    (t/'setups.json.gz').symlink_to(root/'setups.json.gz')
    subprocess.run([sys.executable,t/'verify.py',*sys.argv[1:]],check=True)
