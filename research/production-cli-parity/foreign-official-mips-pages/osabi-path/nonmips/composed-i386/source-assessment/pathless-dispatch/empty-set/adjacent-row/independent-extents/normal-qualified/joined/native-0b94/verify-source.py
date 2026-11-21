"""Check the bytes read by the independent compiler before building the selected Git tree."""
import hashlib,json,subprocess,sys
from pathlib import Path
repo, old, new, donor, output=sys.argv[1:]
g=lambda *args:subprocess.check_output(['git','-C',repo,*args])
names=g('diff','--name-only',old,new,'--','lean').decode().splitlines()
rows={}
for name in names:
    expected=g('show',new+':'+name)
    source=Path(donor)/Path(name).relative_to('lean')
    actual=source.read_bytes()
    assert expected==actual,(name,source)
    rows[name]=hashlib.sha256(actual).hexdigest()
assert rows
Path(output).write_text(json.dumps({'baseline':old,'source':new,'files':rows},indent=2,sort_keys=True)+'\n')
