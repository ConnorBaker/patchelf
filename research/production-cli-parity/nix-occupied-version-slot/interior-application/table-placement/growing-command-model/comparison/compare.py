import json,gzip,pathlib as P,hashlib as H,sys,os,subprocess as S
# python3 compare.py BASELINE_PROOF_DIR VERIFIED_WORK LEAN_SDK COMPARE_WORK
D,verified,sdk,J=[P.Path(x).resolve() for x in sys.argv[1:]]
here=P.Path(__file__).resolve().parent
(J/'lib').mkdir(parents=True,exist_ok=True)
(J/'source').mkdir(exist_ok=True)
for p in here.glob('*.lean'):(J/'source'/p.name).write_bytes(p.read_bytes())
os.environ['LEAN_PATH']=os.pathsep.join(map(str,[J/'lib',verified/'lib',D/'lib']))
os.environ['PATH']=str(sdk/'bin')+os.pathsep+os.environ['PATH']
d=json.load(gzip.open(D/'sources.json.gz')); keys=set()
def walk(n):
 if n not in keys:
  keys.add(n)
  for k in d[n]['direct']:walk(k)
walk('LiteralPublication'); active={'HashReplay'};previous=set()
while active!=previous:
 previous=set(active); active|={k for k in keys if active.intersection(d[k]['direct'])}
done=set()
while done!=active:
 ready=sorted(k for k in active-done if set(d[k]['direct'])&active<=done)
 assert ready
 for n in ready:
  p=J/'source'/(n+'.lean'); o=J/'lib'/(n+'.olean')
  if n not in ('HashReplay','LiteralPublication'):
   b=(D/'source'/p.name).read_bytes();assert H.sha256(b).hexdigest()==d[n]['sourceSha'];p.write_bytes(b)
  run=S.run(['lean','-j1','-DwarningAsError=true','-o',o,p.name],cwd=p.parent,check=True,capture_output=True)
  assert b'sorryAx' not in run.stdout
  print(n,H.sha256(p.read_bytes()).hexdigest(),H.sha256(o.read_bytes()).hexdigest(),flush=True)
 done.update(ready)

S.run(['lean','-DwarningAsError=true','-o',J/'lib/BothCommand.olean','BothCommand.lean'],cwd=J/'source',check=True)
S.run(['leanchecker','BothCommand'],cwd=J/'source',check=True)
