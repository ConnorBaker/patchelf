"""Run the rebound source qualifier and compare literal certificates to each normal output."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ['sdk','product','imports','writer','fixtures','out']:
    p.add_argument('--'+key,required=True,type=lambda x: Path(x).resolve())
args=p.parse_args()
args.out.mkdir()
prefix=os.pathsep.join(str(x) for x in (args.imports,args.product/'.lake/build/lib/lean',
                                       args.product/'.lake/packages/Cli/.lake/build/lib/lean'))
env=dict(os.environ,LEAN_PATH=prefix)
src=Path(__file__).with_name('Qualify.lean').read_text()
driver=args.out/'Witness.lean'
driver.write_text(src+'''
#eval show IO Unit from do
  let some input ← IO.getEnv "REMOVAL_SOURCE" | throw <| IO.userError "missing original"
  let some output ← IO.getEnv "REMOVAL_CERT" | throw <| IO.userError "missing destination"
  observeCertificate input output
''')
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
cases={}
for name in ['also-suffix','required','reopened']:
    original=args.out/name
    original.write_bytes((args.out/'also-suffix-native' if name=='reopened' else args.fixtures/(name+'.in')).read_bytes())
    before=sha(original)
    cert=args.out/(name+'-cert')
    native=args.out/(name+'-native')
    c=subprocess.run([args.sdk/'lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000',driver],cwd=args.out,
              env=dict(env,REMOVAL_SOURCE=str(original),REMOVAL_CERT=str(cert)),text=True,capture_output=True)
    n=subprocess.run([args.writer,'--remove-needed','libfoo.so','--output',native,original],text=True,capture_output=True)
    assert n.returncode==0 and sha(original)==before
    row={'input':before,'native':sha(native)}
    if name=='reopened':
        assert c.returncode and not cert.exists() and native.read_bytes()==original.read_bytes()
        row['qualifier']='declined'
    else:
        if c.returncode: raise RuntimeError(c.stdout+c.stderr)
        assert cert.read_bytes()==native.read_bytes()
        row.update(cert=sha(cert),source=c.stdout.strip())
        assert row['source']==f"(5, 10, {58 if name=='also-suffix' else 57})"
    cases[name]=row
(args.out/'result.json').write_text(json.dumps(cases,indent=2)+'\n')
