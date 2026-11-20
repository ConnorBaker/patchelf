import subprocess as s, pathlib,os,json,statistics,sys
p=pathlib.Path; sdk,old,new=map(p,sys.argv[1:]);envs=[dict(os.environ,LEAN_PATH=str(lp)) for lp in (old,new)]
def run(i,f,args):return s.check_output([sdk/'bin/lean','-j1','--run',f,*args],env=envs[i],text=True).strip()
cases=[run(i,'Case.lean',[]) for i in range(2)];assert cases[0]==cases[1];print(cases[0],flush=True)
results={}
for m in ['one','none','two','all']:
 results[m]=[[],[]]
 for rep in range(3):
  for i in ([0,1] if rep%2==0 else [1,0]):
   row=list(map(int,run(i,'Bench.lean',['8000','25',m]).split()))
   results[m][i].append(row)
 assert len({r[0] for rs in results[m] for r in rs})==1
 print(m,[list(map(statistics.median,zip(*rs))) for rs in results[m]],flush=True)
pathlib.Path('results.json').write_text(json.dumps({'cases':cases,'benchmarks':results},indent=2)+'\n')
