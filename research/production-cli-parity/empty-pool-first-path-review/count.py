from pathlib import Path
import hashlib,re,subprocess,json
def census(ref):
 names=subprocess.check_output(['git','ls-tree','-r','--name-only',ref,'lean'],text=True).splitlines()
 mods={'.'.join(Path(p).relative_to('lean').with_suffix('').parts):p for p in names if p.endswith('.lean')}
 roots={}
 pat=re.compile(r'^(?:(?:public|private|meta) )*import (?:all )?([\w. ]+)',re.M)
 def visit(m):
  if m in roots:return
  s=subprocess.check_output(['git','show',ref+':'+mods[m]],text=True);roots[m]=s
  for g in pat.findall(s):
   for n in g.split():
    if n in mods:visit(n)
 visit('Patchelf.Main')
 return {'modules':len(roots),'physical':sum(len(s.splitlines()) for s in roots.values()),'nonblank':sum(bool(l.strip()) for s in roots.values() for l in s.splitlines())}
print(json.dumps({ref:census(ref) for ref in ['c728442f','c79c69e0']},indent=2))
