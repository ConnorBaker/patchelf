from pathlib import Path
import re,json,collections
d=Path(__file__).resolve().parent
roster=json.loads((d/'corpus.json').read_text())
actualSource=(d/'orig-areas.log').read_text().replace('\n ',' ')
def parse(line):
 i,s=line.split('\t',1);assert s.startswith('Except.ok'),s;return int(i),[(w,k,int(a),int(n),int(nonzero)) for w,k,a,n,nonzero in re.findall(r'"(linux|glibc):(load|dynamic):(\d+):(\d+):(\d+)"',s)]
r=dict(map(parse,actualSource.splitlines()));assert len(r)==42
print('roles',collections.Counter((w,k,bool(nz)) for ls in r.values() for w,k,a,n,nz in ls));print('files',{kind:sum(any(k==kind for _,k,a,n,nz in ls)for ls in r.values()) for kind in ['dynamic','load']})
