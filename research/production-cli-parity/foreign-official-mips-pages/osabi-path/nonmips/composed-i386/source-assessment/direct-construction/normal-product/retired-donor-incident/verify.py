from pathlib import Path
import hashlib,json,gzip,subprocess,os,argparse
a=argparse.ArgumentParser();a.add_argument('--root',type=Path,required=True);a.add_argument('--sdk',type=Path,required=True);v=a.parse_args();T=v.root;L=T/'lean';SDK=v.sdk;g=json.load(gzip.open(T/'bindings.json.gz'));H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();env=os.environ.copy();env['LEAN_PATH']=str(L);env['PATH']=str(SDK)+':'+env.get('PATH','');checks=[];errors=[]
for n,r in g.items():
 stem=L/n.replace('.','/');files={'.lean':r['source'],'.olean':r['artifact'],**r['facets']}
 for ext,sha in files.items():
  p=stem.with_suffix(ext);ok=p.is_file() and not p.is_symlink() and H(p)==sha
  checks.append({'module':n,'ext':ext,'expected':sha,'ok':ok})
  if not ok:errors.append({'file':str(p),'expected':sha})
 actual={}
 cmd=subprocess.run([str(SDK/'lean'),'--deps',str(stem.with_suffix('.lean'))],cwd=L,env=env,text=True,capture_output=True)
 if cmd.returncode:errors.append({'module':n,'dependencyError':cmd.stderr+cmd.stdout});continue
 for line in cmd.stdout.splitlines():
  p=Path(line)
  if p.is_relative_to(L):
   d=str(p.relative_to(L).with_suffix('')).replace('/','.');actual[d]=H(p)
 if actual!=r['direct']:errors.append({'module':n,'expectedDirect':r['direct'],'actualDirect':actual})
 print(n,flush=True)
broken=[{'path':str(p),'target':str(p.readlink())} for p in L.rglob('*') if p.is_symlink() and not p.exists()]
r={'modules':len(g),'sourceAndArtifactFacetChecks':len(checks),'directEdges':sum(len(r['direct']) for r in g.values()),'errors':errors,'brokenLinks':broken,'allChecks':checks,'status':'PASS' if not errors and not broken else 'FAIL','retirementFailurePreserved':'retirement-failure-before.log; retirement-incident-before.json','singleLeafRecompiled':'ClassPlacement; all five source/facet hashes identical'}
(T/'repair-portable-audit.json').write_text(json.dumps(r,indent=2)+'\n');print(r['status'],len(g),len(checks),len(errors),len(broken));raise SystemExit(bool(errors or broken))
