import argparse, subprocess,json,hashlib,re
from pathlib import Path
R = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser(description="Count production sources and the actual Main import cone using Git blobs.")
parser.add_argument("--refs", nargs="+", default=["82271d0", "994e9c1", "1de6e3c", "ce64dc3"])
parser.add_argument("--out", type=Path, default=Path("/tmp/patchelf-production-cost-20261119/production-source-costs.json"))
parser.add_argument("--compact", action="store_true", help="Write category and Main totals plus changes after the first baseline.")
args = parser.parse_args()
def git(*a):return subprocess.check_output(['git','-C',R,*a])
def uncomment(s):
 out=[];i=0;depth=0;string=False
 while i<len(s):
  if depth:
   if s[i:i+2]=='/-':depth+=1;i+=2
   elif s[i:i+2]=='-/':depth-=1;i+=2
   else:out.append('\n' if s[i]=='\n' else ' ');i+=1
  elif not string and s[i:i+2]=='/-':depth=1;i+=2
  elif not string and s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:
   c=s[i];out.append(c)
   if c=='"' and (i==0 or s[i-1]!='\\'):string=not string
   i+=1
 return ''.join(out)
def category(n):
 if n.startswith('lean/tests/') or n.endswith('/SpliceSimprocTest.lean'):return 'tests_and_fixtures'
 if n=='lean/AxiomCheck.lean':return 'verification_driver'
 if n.startswith('lean/ffi/'):return 'ffi'
 if n in ['lean/lakefile.lean','lean/lakefile.toml','lean/lean-toolchain','lean/lake-manifest.json','lean/.gitignore']:return 'configuration'
 if n.endswith('.lean') and (n=='lean/Patchelf.lean' or n.startswith('lean/Patchelf/')):return 'production_lean_library_executable_mixed_proofs'
 if n.endswith(('.md','.rst','.txt')):return 'documentation'
 return 'other_lean_tree_files'
def total(files):return {'files':len(files),'physical':sum(x['physical'] for x in files),'nonblank':sum(x['nonblank'] for x in files),'bytes':sum(x['bytes'] for x in files)}
D={'method':{'authority':'exact git ls-tree/show blobs, no worktree source counts','physical':'bytes.splitlines()','nonblank':'nonempty strip() byte lines','production_scope':'lean/Patchelf.lean + lean/Patchelf/**/*.lean, excluding named SpliceSimprocTest; proofs mixed in library counted fully','main_closure':'actual comment-stripped import commands, public/private/meta modifiers tolerated; project modules resolved from all lean/**/*.lean, transitive from Patchelf.Main','limits':'source sizes, not runtime/binary size or declaration-level proof erasure; imported external Lean/Cli/SDK source excluded, imports listed; no build or theorem-coverage claim'},'revisions':{}}
for ref in args.refs:
 full=git('rev-parse',ref).decode().strip();names=git('ls-tree','-r','--name-only',full,'--','lean').decode().splitlines();files={};mods={}
 for n in names:
  b=git('show',full+':'+n);lines=b.splitlines();x={'path':n,'git_blob':git('rev-parse',full+':'+n).decode().strip(),'sha256':hashlib.sha256(b).hexdigest(),'physical':len(lines),'nonblank':sum(bool(t.strip()) for t in lines),'bytes':len(b),'category':category(n)}
  if n.endswith('.lean'):
   x['module']=n[5:-5].replace('/','.');s=uncomment(b.decode());x['imports']=[]
   for line in s.splitlines():
    m=re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+?)\s*$',line)
    if m:x['imports']+=m.group(1).split()
   x['ffi_annotations']=[{'line':i,'annotation':line.strip()} for i,line in enumerate(s.splitlines(),1) if '@[extern' in line]
   mods[x['module']]=n
  files[n]=x
 seen=set();todo=['Patchelf.Main'];external=set()
 while todo:
  m=todo.pop()
  if m in seen:continue
  if m not in mods:external.add(m);continue
  seen.add(m);todo+=files[mods[m]].get('imports',[])
 cats={c:total([x for x in files.values() if x['category']==c]) for c in sorted(set(x['category'] for x in files.values()))}
 D['revisions'][ref]={'commit':full,'categories':cats,'main_closure':dict(total([files[mods[m]] for m in sorted(seen)]),modules=sorted(seen),source_files=[mods[m] for m in sorted(seen)],external_imports=sorted(external),proof_classification='mixed runtime/proofs, no erasure discount'),'all_lean_tree':total(list(files.values())),'excluded_from_production_lean':[n for n,x in files.items() if x['category']!='production_lean_library_executable_mixed_proofs'],'files':files}
if args.compact:
    snapshots = D["revisions"]
    summaries = {}
    for ref, data in snapshots.items():
        main = {key: data["main_closure"][key] for key in ("files", "physical", "nonblank", "bytes")}
        summaries[ref] = {"commit": data["commit"], "categories": data["categories"], "main": main}
    changes = {}
    # Historical original-to-baseline file changes are in the original full ledger.
    for before, after in zip(args.refs[1:], args.refs[2:]):
        old, new = snapshots[before]["files"], snapshots[after]["files"]
        delta = {}
        for path in sorted(old.keys() | new.keys()):
            a, b = old.get(path, {}), new.get(path, {})
            if a.get("git_blob") != b.get("git_blob"):
                delta[path] = {"before": a.get("git_blob"), "after": b.get("git_blob"),
                               "category": (b or a)["category"],
                               "physical_delta": b.get("physical", 0) - a.get("physical", 0),
                               "nonblank_delta": b.get("nonblank", 0) - a.get("nonblank", 0)}
        changes[before + ".." + after] = delta
    args.out.write_text(json.dumps({"method": D["method"], "revisions": summaries,
                                    "changed_lean_tree_blobs": changes}, indent=2) + "\n")
    raise SystemExit(0)
for a,b in [('82271d0','994e9c1'),('994e9c1','ce64dc3'),('82271d0','ce64dc3'),('1de6e3c','ce64dc3')]:
 if a not in D['revisions'] or b not in D['revisions']: continue
 aa=D['revisions'][a];bb=D['revisions'][b];changes={'added':[],'removed':[],'changed':[]}
 for n in sorted(set(aa['files'])|set(bb['files'])):
  if n not in aa['files']:changes['added'].append(n)
  elif n not in bb['files']:changes['removed'].append(n)
  elif aa['files'][n]['sha256']!=bb['files'][n]['sha256']:changes['changed'].append(n)
 changes['production_delta']={k:bb['categories']['production_lean_library_executable_mixed_proofs'][k]-aa['categories']['production_lean_library_executable_mixed_proofs'][k] for k in ['files','physical','nonblank','bytes']};changes['main_closure_delta']={k:bb['main_closure'][k]-aa['main_closure'][k] for k in ['files','physical','nonblank','bytes']};D.setdefault('comparisons',{})[a+'..'+b]=changes
D['formal_research_comparison']={'manifest': '/tmp/patchelf-checked-useful-independent-_fzche7v/bundle-final/manifest.json', 'manifest_sha256': 'aada594aa45181600b6f709ec83dae6eb2cb4bc86ce9c3e1fffdcb41a11a4aa6', 'selected_catalogue': {'files': 313, 'physical': 27337, 'nonblank': 25166}, 'useful_theorem_project_cone': {'files': 268, 'physical': 25041, 'nonblank': 22989}, 'source_qualifier_actual_execution_cone': {'files': 278, 'physical': 25534, 'nonblank': 23446}, 'normal_typed_cli_project_cone': {'files': 113, 'physical': 13402, 'nonblank': 12042}, 'qualification': 'Separate bounded research implementation and source-useful checked contract, not production feature parity or a like-for-like size victory. Proofs mixed and fully counted; SDK/mathlib external source excluded in both project counts.'}
out=args.out;out.parent.mkdir(parents=True,exist_ok=True);out.write_text(json.dumps(D,indent=2)+'\n')
for n,d in D['revisions'].items():print(n,d['categories'], 'MAIN', {k:d['main_closure'][k] for k in ['files','physical','nonblank']},'EXTERNAL',d['main_closure']['external_imports'])
print('sha256',hashlib.sha256(out.read_bytes()).hexdigest())
