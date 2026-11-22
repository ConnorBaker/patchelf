from pathlib import Path
import re,json,hashlib,difflib,gzip
s=Path(__file__).resolve().parent;old=s/'repair-evidence/base-c';new=s/'product/lean/.lake/build/ir';sha=lambda b:hashlib.sha256(b).hexdigest()
modules={'PathOccurrences':('Patchelf.CLI.PathOccurrences',new/'Patchelf/CLI/PathOccurrences.c'),'PathVersionPlacement':('Patchelf.Elf.PathVersionPlacement',new/'Patchelf/Elf/PathVersionPlacement.c')}
prefix='lp_patchelf_Patchelf_'
def function(text,name):
 m=re.search(r'^LEAN_EXPORT [^;{}\n]+\b'+re.escape(name)+r'\([^;{}]*\) \{',text,re.M);assert m,name
 i=m.end();depth=1
 while depth:
  if text[i]=='{':depth+=1
  if text[i]=='}':depth-=1
  i+=1
 return text[m.start():i]
texts={};records={}
for key,(module,path)in modules.items():
 a=(old/(module+'.c')).read_text();b=path.read_text();texts[key]=(a,b);records[key]={'selectedSHA':sha(a.encode()),'candidateSHA':sha(b.encode()),'selectedCBytes':len(a.encode()),'candidateCBytes':len(b.encode())}
def normalize(x):
 return x.replace('repairVersion','validatedRepair').replace('PathVersionPlacement_repair___redArg','PathVersionPlacement_REPAIR').replace('PathVersionPlacement_repair','PathVersionPlacement_REPAIR')
pairs=[('repair-constructor','PathOccurrences',prefix+'CLI_PathOccurrences_repairVersion',prefix+'CLI_PathOccurrences_validatedRepair'),('accept-callback','PathOccurrences',prefix+'CLI_PathOccurrences_repairVersion___lam__0',prefix+'CLI_PathOccurrences_validatedRepair___lam__0'),('checkOrRepair','PathOccurrences',prefix+'CLI_PathOccurrences_checkOrRepair',prefix+'CLI_PathOccurrences_checkOrRepair'),('generic-repair-core','PathVersionPlacement',prefix+'Elf_ClassView_PathVersionPlacement_repair',prefix+'Elf_ClassView_PathVersionPlacement_repair___redArg')]
comparisons={};out=s/'c-pair-evidence';out.mkdir(exist_ok=True)
for label,module,on,nn in pairs:
 a,b=texts[module];x=function(a,on);y=function(b,nn);nx,ny=normalize(x),normalize(y);comparisons[label]={'selectedSymbol':on,'candidateSymbol':nn,'selectedFunctionBytes':len(x),'candidateFunctionBytes':len(y),'equalAfterDeclaredSymbolRenames':nx==ny,'selectedFunctionSHA':sha(x.encode()),'candidateFunctionSHA':sha(y.encode())};(out/(label+'.diff')).write_text(''.join(difflib.unified_diff(nx.splitlines(True),ny.splitlines(True),'selected-renamed','candidate-renamed')));(out/(label+'-selected.c')).write_text(x+'\n');(out/(label+'-candidate.c')).write_text(y+'\n')
for k,(a,b)in texts.items():
 for label,text in [('selected',a),('candidate',b)]:
  with gzip.open(out/(k+'-'+label+'.c.gz'),'wb')as f:f.write(text.encode())
(s/'c-pairs.json').write_text(json.dumps({'modules':records,'normalization':'only repairVersion→validatedRepair and old repair/new repair___redArg→same REPAIR symbol; no body/constant/variable rewriting','comparisons':comparisons},indent=2)+'\n');print(json.dumps(comparisons,indent=2))
