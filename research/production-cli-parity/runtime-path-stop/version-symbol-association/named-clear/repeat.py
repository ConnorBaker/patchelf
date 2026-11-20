import hashlib, json, subprocess, sys
from pathlib import Path
editor, work = map(Path, sys.argv[1:])
results = []
for row in json.loads((work/"result.json").read_text()):
    if row["rc"]: continue
    stem = row["source"]+"-"+"-".join(row["wanted"])+str(row["force"])
    src, out = work/(stem+".so"), work/(stem+"-repeat.so")
    old = src.read_bytes()
    args = [editor,*(['--force-rpath'] if row['force'] else []),'--set-rpath','$ORIGIN/new',
            *[arg for name in row['wanted'] for arg in ['--clear-symbol-version',name]],'--output',out,src]
    r = subprocess.run(args, capture_output=True,text=True)
    same = r.returncode == 0 and old == out.read_bytes()
    assert src.read_bytes() == old
    results.append([stem,r.returncode,same,r.stderr])
(work/'repeats.json').write_text(json.dumps(results,indent=2)+'\n')
print(len(results), sum(x[2] for x in results))
