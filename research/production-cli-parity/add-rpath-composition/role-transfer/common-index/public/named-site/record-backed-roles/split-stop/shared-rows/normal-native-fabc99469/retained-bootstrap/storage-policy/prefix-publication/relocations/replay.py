"""Recheck selected non-i386 records from a bound prefix-publication dependency path."""
import argparse, gzip, hashlib, json, os, runpy, shutil, struct, subprocess, tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
SDK=Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin"
LEAVES=["ShiftedRelocations","CoordFrame","PrefixRelocations","WithRelocations","RelocCase","Damage","Raw"]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def verify(roots,sdk,work,source):
    parent=json.loads(gzip.decompress((HERE.parent/"bindings.json.gz").read_bytes()))
    published=json.loads((HERE.parent/"controls.json").read_text())
    needed=set()
    def ancestor(n):
        if n not in needed:
            needed.add(n)
            for other in parent[n]["imports"]:ancestor(other)
    for n in ["PrefixOriginal","Patchelf.Main"]:ancestor(n)
    parent={n:v for n,v in parent.items() if n in needed}
    graph=parent.copy();env={**os.environ,"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":os.pathsep.join(map(str,[work,*roots]))}
    def lean(*args):
        return subprocess.run([sdk/"lean","-DwarningAsError=true",*args],env=env,cwd=work,check=True,text=True,capture_output=True).stdout
    def locate(n,ext):
        rel=n.replace(".","/")+ext
        return next(p/rel for p in [work,*roots] if (p/rel).is_file())
    def deps(f):
        ds=[Path(s) for s in lean("--deps",f).splitlines()]
        return sorted({'.'.join(d.relative_to(root).with_suffix('').parts) for d in ds for root in [work,*roots] if d.is_relative_to(root)})
    for n,r in parent.items():
        f=locate(n,'.lean');assert sha(f)==r['src'],n
        for e,h in r['facets'].items(): assert sha(locate(n,e))==h,(n,e)
    for n in LEAVES:
        f=work/(n+".lean");shutil.copyfile(HERE/f.name,f);lean("-o",n+".olean",f.name)
        graph[n]={"src":sha(f),"lines":len(f.read_bytes().splitlines()),"imports":deps(f),"facets":{e:sha(f.with_suffix(e)) for e in [".olean",".ir",".olean.private",".olean.server"] if f.with_suffix(e).is_file()}}
    subprocess.run([sdk/"leanchecker","WithRelocations"],env=env,cwd=work,check=True,capture_output=True)
    audit='import WithRelocations\nimport Lean\nopen Lean Elab Command\nrun_elab do\n  let e ← getEnv\n  let mut count := 0\n  for (n,_) in e.constants.toList do\n    let some i := e.getModuleIdxFor? n | continue\n    if '+str(['MARK'])+'.contains e.header.moduleNames[i]! then\n      let a ← Lean.collectAxioms n\n      unless a.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{n} {a}"\n      count := count+1\n  logInfo m!"standard {count}"\n'
    (work/'Audit.lean').write_text(audit.replace(str(['MARK']),'['+','.join('`'+n for n in LEAVES[:4])+']'))
    checked=lean("Audit.lean").strip()
    def cost(*names):
        seen=set()
        def add(i):
            if i not in seen:
                seen.add(i)
                for j in graph[i]['imports']:add(j)
        for n in names:add(n)
        return [len(seen),sum(graph[n]['lines'] for n in seen),sum(len(graph[n]['imports']) for n in seen)]
    base=source.read_bytes(); original=work/'original';original.write_bytes(base)
    assert sha(original)==published['original']['input']
    ph=struct.unpack_from('<Q',base,32)[0];sz,count=struct.unpack_from('<HH',base,54)
    at,=[struct.unpack_from('<Q',base,x+8)[0] for x in range(ph,ph+sz*count,sz) if struct.unpack_from('<I',base,x)[0]==2]
    adr=next(i+8 for i in range(at,at+416,16) if struct.unpack_from('<Q',base,i)[0]==7)
    for name,va in [('rela-first',64),('rela-overlap',128)]:
        b=bytearray(base);struct.pack_into('<Q',b,adr,va);(work/name).write_bytes(b)
        assert sha(work/name)==published[name]['input']
    cases={}
    for n,name,operand,dest in [('original','original','$ORIGIN/../lib','elected1'),('again','elected1','$ORIGIN/plugins','elected2'),('rela-first','rela-first','$ORIGIN/../lib','rela-first.out'),('rela-overlap','rela-overlap','$ORIGIN/../lib','refused')]:
        lean('--run','Raw.lean',name,operand,dest)
        if dest!='refused':assert sha(work/dest)==published[n]['output']
        cases[n]=lean('--run','RelocCase.lean',name,operand,'reject' if dest=='refused' else dest).strip()
    for k in [3072,3089]:
        b=bytearray((work/'elected1').read_bytes());b[k]^=1;f=work/f'flip-{k}';f.write_bytes(b)
        cases[f.name]=lean('--run','Damage.lean',original,f).strip()
    guests=runpy.run_path(str(HERE/'guest.py'))['run_bash']({n:work/n for n in ['original','elected1','elected2','rela-first','rela-first.out','rela-overlap','refused','flip-3072','flip-3089']})
    return {'parent':hashlib.sha256(json.dumps(parent,sort_keys=True).encode()).hexdigest(),'graph':{n:graph[n] for n in LEAVES},'audit':checked,
        'costs':{'+'.join(group):cost(*group) for group in [('PrefixOriginal',),('PrefixRelocations',),('WithRelocations',),('Patchelf.Main','PrefixOriginal'),('Patchelf.Main','WithRelocations'),tuple(['Patchelf.Main',*LEAVES])]},
        'cases':cases,'guest':guests}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('prefix',help='Colon-separated complete PrefixOriginal proof and assigned product tiers')
    p.add_argument('--sdk',type=Path,default=SDK)
    p.add_argument('--source',type=Path,default=Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1'))
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='verify-prefix-relocs-') as td:
        result=verify([Path(s).resolve() for s in a.prefix.split(':')],a.sdk.resolve(),Path(td),a.source.resolve())
        assert result==json.loads((HERE/'verified.json').read_text())
        print(json.dumps(result['costs'],indent=2),result['audit'])
