"""Recover the actual guest observation after the upstream script's first layout assertion."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess
p=argparse.ArgumentParser(description=__doc__)
for k in ('run','fixtures','sysroot','qemu'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
def loads(file):
    rows=subprocess.check_output(['readelf','-lW',file],text=True).splitlines()
    return [(int(r.split()[1],16),int(r.split()[2],16)) for r in rows if r.split()[:1]==['LOAD']]
def run(file):
    proc=subprocess.run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(a.fixtures.resolve()),file],capture_output=True,timeout=30)
    return dict(exit=proc.returncode,stdout=proc.stdout.decode(),stderr=proc.stderr.decode())
src=a.fixtures/'main-no-pie'
path=a.run/'tests/scratch/executable-page-growth/main'
strip=a.run/'tests/strip-guests/8192-strip'
sl=loads(src);pl=loads(path);z=loads(strip)
rows=dict(first_load_source=sl[0][1],first_load_emitted=pl[0][1],decrement=sl[0][1]-pl[0][1],
          changed_file=hashlib.sha256(path.read_bytes()).hexdigest(),guest=run(path),
          strip_8192_load_address_minus_file_offset=[v-o for o,v in z[:2]])
(a.run/'continued-first.json').write_text(json.dumps(rows,indent=2)+'\n')
