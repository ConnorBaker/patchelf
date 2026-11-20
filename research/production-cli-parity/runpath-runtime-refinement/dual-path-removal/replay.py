"""Replay actual dual-table removal, guest search and stable no-path identity."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ['cli','fixtures','qemu','sysroot','out']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
def call(xs,env=None):return subprocess.run(list(map(str,xs)),env=env,capture_output=True,timeout=20)
report={}
for name in ['aa','ab','ba','bb']:
 src=a.fixtures/name;old=src.read_bytes();dst=a.out/name
 r=call([a.cli,'--remove-rpath','--output',dst,src]);assert r.returncode==0,(name,r.stderr)
 assert src.read_bytes()==old
 dst.chmod(0o755)
 wanted='e30f39de0c80537b9f752afd936ac5e00df857a4c0819fe413f51a75c96d3868'
 assert sha(dst.read_bytes())==wanted
 again=a.out/(name+'-again');againRun=call([a.cli,'--remove-rpath','--output',again,dst])
 assert againRun.returncode==0 and again.read_bytes()==dst.read_bytes()
 observations={}
 for label,flags in [('symbols',['-sW']),('relocations',['-rW'])]:
  before=call(['readelf',*flags,src]);after=call(['readelf',*flags,dst])
  assert before.returncode==after.returncode==0 and before.stdout==after.stdout
  observations[label]=sha(before.stdout)
 statuses=[]
 for provider,want in [(None,127),('a',35),('b',88)]:
  env={'PATH':'/usr/bin:/bin','LANG':'C'}
  if provider:env['LD_LIBRARY_PATH']=str((a.fixtures/provider).resolve())
  guest=call([a.qemu,'-L',a.sysroot,dst],env)
  assert guest.returncode==want,(name,provider,guest.returncode,guest.stderr)
  statuses.append(dict(provider=provider,status=guest.returncode))
 report[name]=dict(source=sha(old),output=wanted,repeatIdentical=True,retained=observations,guest=statuses)
(a.out/'report.json').write_text(json.dumps(dict(cli=sha(a.cli.read_bytes()),cases=report),indent=2)+'\n')
print('PASS four actual removals, identities, retained readers and provider controls')
