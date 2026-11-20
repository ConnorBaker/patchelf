import json,hashlib,sys,subprocess,os
from pathlib import Path
x=Path.cwd(); src=x/'source/lean'; base=Path(sys.argv[1]); sdk=Path(sys.argv[2]).resolve()
out={}; direct={}; mismatches=[]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
# The compiler reports names even when files for unchanged dependencies lie in the donor prefix.
def go(n):
 if n in out:return
 stem=Path(*n.split('.'));f=(src/stem).with_suffix('.lean')
 if not f.exists():f=(base/'src'/stem).with_suffix('.lean')
 if not f.exists():raise ValueError(n)
 dep=subprocess.run([sdk/'bin/lean','--deps',f],env=dict(os.environ,LEAN_PATH=str(base/'lib')),capture_output=True,text=True)
 if dep.returncode:
  raise ValueError((n,dep.stderr+dep.stdout))
 names=[]; abi={}
 for line in dep.stdout.splitlines():
  p=Path(line)
  if p.is_relative_to(sdk):abi[str(p.relative_to(sdk))]=sha(p)
  elif p.is_relative_to(base/'lib'):names.append('.'.join(p.relative_to(base/'lib').with_suffix('').parts))
  else:raise ValueError(line)
 old=(base/'src'/stem).with_suffix('.lean')
 facet=(base/'lib'/stem).with_suffix('.olean')
 out[n]={'source':sha(f),'lines':len(f.read_text().splitlines()),'nonblank':sum(bool(l.strip())for l in f.read_text().splitlines()),'direct':names,'sdk':abi,'donor_source_equal':old.exists() and sha(old)==sha(f),'donor_olean':sha(facet) if facet.is_file() else None}
 for k in names:go(k)
go('Patchelf.Main')
def cone(n):
 seen=set()
 def w(n):
  if n not in seen:
   seen.add(n)
   for d in out[n]['direct']:w(d)
 w(n);return seen
stats={}
for n in ['Patchelf.Elf.PathSymbolNames','Patchelf.Elf.PathVersionNeeds','Patchelf.Main']:
 c=cone(n);stats[n]={'modules':len(c),'lines':sum(out[i]['lines']for i in c),'nonblank':sum(out[i]['nonblank']for i in c),'source_changed_vs_donor':sorted(i for i in c if not out[i]['donor_source_equal']),'missing_donor':sorted(i for i in c if out[i]['donor_olean'] is None)}
a=set(out);rev=['Patchelf.Elf.PathSymbolNames'];s=set(rev)
while True:
 t=s|{n for n in a if set(out[n]['direct'])&s}
 if s==t:break
 s=t
stats['affected_product_main_reverse']=sorted(s)
Path('inventory.json').write_text(json.dumps({'records':out,'counts':stats},sort_keys=True,indent=2)+'\n')
print(stats)
