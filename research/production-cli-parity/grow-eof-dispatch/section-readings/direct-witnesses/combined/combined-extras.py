import pathlib,subprocess as sp,os,json,graphlib,time
D=pathlib.Path(__file__).parent;W=D/'combined';S=pathlib.Path(os.environ['PROOF_SDK']);g=json.load(open(D/'full-product-graph.json'));todo=set(json.load(open(D/'extra-source-closure.json')));reverse=set(json.load(open(D/'combined-reverse.json')));env=dict(os.environ,LEAN_PATH=str(W),PATH=str(S)+':'+os.environ['PATH']);results=[]
for k in graphlib.TopologicalSorter({k:set(g[k])&todo for k in todo}).static_order():
 for n in set(g[k])&reverse:
  while not (D/'combined-logs'/(n+'.done')).exists():
   if (D/'combined-build-result.json').exists():raise RuntimeError('blocked '+n)
   time.sleep(.2)
 rel=pathlib.Path(k.replace('.','/'));cmd=[S/'lean','-s','131072']
 if k!='Patchelf.Elf.Tactic.SpliceSimprocTest':cmd+=['-DwarningAsError=true']
 cmd+=['-o',rel.with_suffix('.olean'),rel.with_suffix('.lean')]
 with open(D/'combined-logs'/('extra-'+k+'.log'),'w') as f:r=sp.run(cmd,cwd=W,env=env,stdout=f,stderr=sp.STDOUT)
 results.append([k,r.returncode]);print(k,r.returncode,flush=True)
 if r.returncode:break
(D/'combined-extra-build.json').write_text(json.dumps(results,indent=2)+'\n')
