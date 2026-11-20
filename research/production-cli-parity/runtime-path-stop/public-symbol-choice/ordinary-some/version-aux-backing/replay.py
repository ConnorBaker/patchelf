"""Run the split Vernaux control with the supplied native editor on AArch64 Linux."""
import argparse
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--unowned-header',action='store_true')
p.add_argument('editor',type=Path)
p.add_argument('output',type=Path)
a=p.parse_args()
q=Path(__file__).resolve().parent
d=a.output.resolve()
d.mkdir()
raw=[]
for name in ('runtime-base','linked-base'):
    path=d/(name+'.so')
    path.write_bytes(gzip.decompress((q/(name+'.so.gz')).read_bytes()))
    raw.append(path)
vermap=d/'api.map'
vermap.write_text('VERS_1 { global: api; local: *; };\n')
for name,value in [('old',35),('new',88)]:
    dest=d/name
    dest.mkdir()
    src=dest/'api.c'
    src.write_text(f'int api(void) {{ return {value}; }}\n')
    subprocess.run(['cc','-shared','-fPIC','-Wl,--version-script='+str(vermap),'-Wl,-soname,libhiapi.so',src,'-o',dest/'libhiapi.so'],check=True)
report=json.loads(subprocess.check_output([sys.executable,q/'aux-backing.py',*raw,a.editor.resolve(),d,d/'roles',*(['--unowned-header'] if a.unowned_header else [])]))
(d/'native.json').write_text(json.dumps(report,indent=2)+'\n')
for row in report:
    print(row['name'],row['src'],row['command'],row['target'])
