import json,gzip,hashlib,subprocess,os,sys
from pathlib import Path
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
T=Path(os.environ['T']);b=T/'base';d=T/os.environ.get("BUILD","trial")
ledger=json.loads(gzip.decompress((T/'parent.gz').read_bytes()))
for name,row in ledger.items():
    p=b.joinpath(*name.split('.'))
    assert sha(p.with_suffix('.lean'))==row['source'],name
    for ext,v in row['facets'].items():assert sha(Path(str(p)+ext))==v,(name,ext)
    for n,v in row['direct'].items():assert ledger[n]['facets']['.olean']==v
for n in ['Patchelf.Elf.OrderedAdd','Patchelf.CLI.Flags','Patchelf.Main']:
    rel=Path(*n.split('.'));src=d/rel.with_suffix('.lean');out=subprocess.check_output([os.environ['LEAN'],'--deps',str(rel.with_suffix('.lean'))],cwd=d,env=dict(os.environ,LEAN_PATH=str(d)+':'+str(b)),text=True)
    deps={}
    for line in out.splitlines():
        p=Path(line)
        if not p.is_absolute():p=d/p
        if p.is_relative_to(d) or p.is_relative_to(b):
            key='.'.join(p.relative_to(d if p.is_relative_to(d) else b).with_suffix('').parts)
            deps[key]=sha(p);assert deps[key]==ledger[key]['facets']['.olean'],key
    p=d/rel
    ls=src.read_text().splitlines()
    ledger[n]=dict(source=sha(src),physical=len(ls),nonblank=sum(bool(l.strip()) for l in ls),direct=deps,facets={e:sha(Path(str(p)+e)) for e in ['.olean','.ir','.olean.private','.olean.server'] if Path(str(p)+e).exists()})
for n,row in ledger.items():
    for k,v in row['direct'].items():assert v==ledger[k]['facets']['.olean'],(n,k)
def cost(rows):return [len(rows),sum(x['physical'] for x in rows.values()),sum(x['nonblank'] for x in rows.values()),sum(len(x['direct']) for x in rows.values())]
needed=set()
def walk(n):
    if n not in needed:needed.add(n);[walk(k)for k in ledger[n]['direct']]
walk('Patchelf.Main');assert needed==set(ledger),set(ledger)-needed
(T/os.environ.get("OUTPUT","selected.gz")).write_bytes(gzip.compress(json.dumps(ledger,sort_keys=True).encode(),mtime=0))
print('Main modules/physical/nonblank/direct edges',cost(ledger))
needed.clear();walk('Patchelf.Elf.OrderedAdd')
print('certified constructor',cost({n:ledger[n] for n in needed}))
print('baseline Main',cost(json.loads(gzip.decompress((T/'parent.gz').read_bytes()))))
