"""Compare source/target data in the ordinary editor's actual ELF object reader."""
import json
from pathlib import Path
import subprocess
import sys

work, lean = map(Path, sys.argv[1:])
program = Path(__file__).with_name('ObjectRead.lean')
rows = []
for old,new in [('alias','alias-api'),('adjacent','adjacent-api'),('runtime-only','runtime-only-api'),('alias','alternate')]:
    target = work/(new+'.so')
    obs = subprocess.check_output([lean,'--run',program,work/(old+'.so'),target],text=True)
    syms = subprocess.check_output(['readelf','--dyn-syms','--wide',target],text=True)
    symbol = next(line.strip() for line in syms.splitlines() if line.lstrip().startswith('2:'))
    rows.append({'source':old,'target':new,'initialObjects_equal':obs.strip(),'api_symbol':symbol})
print(json.dumps(rows,indent=2))
