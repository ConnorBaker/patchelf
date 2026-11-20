import pathlib,sys,json,os,subprocess as s,statistics
sdk,old=map(pathlib.Path,sys.argv[1:])
data={}
for mode in ['none','one','two','all']:
 data[mode]=[[],[]]
 for order in [(0,1),(1,0),(0,1)]:
  for i in order:
   out=s.check_output([sdk/'bin/lean','-j1','--run','CarrierBench.lean','8000','25',mode,['list','array'][i]],env=dict(os.environ,LEAN_PATH=str(old)),text=True)
   data[mode][i].append(list(map(int,out.split())))
 assert len({r[0] for rs in data[mode] for r in rs})==1
 print(mode,[list(map(statistics.median,zip(*rs))) for rs in data[mode]],flush=True)
pathlib.Path('carriers.json').write_text(json.dumps(data,indent=2)+'\n')
