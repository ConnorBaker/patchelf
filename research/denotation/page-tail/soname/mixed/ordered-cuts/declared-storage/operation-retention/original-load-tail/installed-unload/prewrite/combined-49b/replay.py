"""Replay the actual 30 ordinary native commands; no compilation or permanent scratch."""
import argparse,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--editor',type=Path,required=True)
p.add_argument('--libz',type=Path,required=True,help='exact host libz1.3 source, SHA checked')
p.add_argument('--report',type=Path)
a=p.parse_args()
repo=next(x for x in HERE.parents if (x/'lean/lakefile.lean').exists())
with tempfile.TemporaryDirectory(prefix='patchelf-soname-comparison-') as tmp:
 w=Path(tmp);shutil.copy2(HERE/'preflight/candidate.json',w/'candidate.json')
 env=os.environ|{'PATCHELF_COMPARISON_WORK':str(w),'PATCHELF_COMPARISON_REPOSITORY':str(repo),'PATCHELF_COMPARISON_LIBZ':str(a.libz.resolve())}
 subprocess.run([sys.executable,HERE/'preflight/driver.py','native',a.editor.resolve()],env=env,check=True)
 result=json.loads((w/'native.json').read_text())
 if a.report:a.report.write_text(json.dumps(result,indent=2)+'\n')
print('PASS30 actual native results, source immutability, modes/sentinels and host libz lifecycle')
