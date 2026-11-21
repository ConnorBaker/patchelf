from pathlib import Path
import argparse, concurrent.futures, gzip, hashlib, json, os, runpy, shutil, struct, subprocess as sp, sys, tempfile

sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
pkg=here.parent;cov=pkg.parent;sys.path.insert(0,str(pkg));import replay,suite,corpus
r=Path(sp.check_output(['git','-C',pkg,'rev-parse','--show-toplevel'],text=True).strip())
baseline='18a66998a1b8d61f3160bc915ffd7a15ab8a8758'
old='9e367fdcdb5183cdd289ae573e88d40444229c2ddd25ae2ae48602869d3f58ab'
def load(p):return json.load(gzip.open(p))
def save(p,record):p.write_bytes(gzip.compress(json.dumps(record,sort_keys=True,indent=2).encode(),mtime=0))
def setup():
 replay.FIXTURES.mkdir()
 try:
  replay.ZSH.mkdir()
  try:
   (d/'stage').mkdir();replay.prepare(d/'stage',r,baseline)
  except BaseException:shutil.rmtree(replay.ZSH);raise
 except BaseException:shutil.rmtree(replay.FIXTURES);raise
def both(rev,sha):
 edit=d/'editor';o=d/'packet';o.mkdir(exist_ok=True);assert suite.digest(edit)==sha
 assert sp.check_output(['git','-C',r,'rev-parse',rev+':lean/tests'])==sp.check_output(['git','-C',r,'rev-parse',baseline+':lean/tests'])
 local=load(pkg/'local-18a66998/local.json.gz')
 def normal():
  code=(pkg/'suite.py').read_text()
  marker='    assert digest(editor)==expected_sha'
  assert code.count(marker)==1
  code=code.replace(marker,"    baseline.update(local=LOCAL['cases'], localScripts=LOCAL['scripts'], localSkipLogs=LOCAL['skipLogs'], native=LOCAL['native'])\n"+marker)
  g={'LOCAL':local,'__name__':'matched'};exec(compile(code,'suite.py','exec'),g);g['BASE']=baseline
  try:
   x=g['suite'](d/'stage',r,edit,rev,sha)
   shutil.copy(d/'stage/suite.json.gz',o/'suite.json.gz');assert all(x['same'].values())
   actual=(d/'stage/local/lean/tests/scratch/73-cli-split-bss.log').read_text()
   (o/'local73.log').write_text(actual)
  finally:shutil.rmtree(replay.ZSH);shutil.rmtree(replay.FIXTURES)
 def installed():
  dest=d/'corpus.json';corpus.main(cov,edit,replay.REFERENCE,sha,dest);x=json.loads(dest.read_text());prev=load(pkg/'zero-extent-86f63c64/corpus.json.gz')
  oldByPath={v['path']:v for v in prev['files']};rows=[]
  for v in x['files']:
   prevv=oldByPath[v['path']];assert v['sha']==prevv['sha'] and v['commands']['upstream']==prevv['commands']['upstream']
   a=v['commands']['candidate'];b=prevv['commands']['candidate'];rows.append(dict(path=v['path'],old=b['exit'],new=a['exit'],sameBytes=b.get('sha')==a.get('sha'),sameResult=b==a,changedFields=[k for k in b if b[k]!=a[k]]))
  save(o/'corpus.json.gz',x);save(o/'paired.json.gz',dict(rows=rows,reportFields=[k for k in prev if prev[k]!=x[k]]))
 def prior():
  sel=d/'selected'
  with sel.open('wb') as h: sp.run(['zstd','-qdc',Path.home()/'.cache/patchelf-research/verified-native'/old/'patchelf.zst'],stdout=h,check=True)
  sel.chmod(0o555)
  f=pkg/'zero-extent-86f63c64/prior.py';source=f.read_text().replace("old='e723ae6fde2df65c01f859151ab1155215b98d8e2d99cda6cc013f151d8024ec'","old="+repr(old)).replace('new='+repr(old),'new='+repr(sha))
  comparator="assert normalize(pair['selected'])==normalize(pair['oneWrite']), (name,kind)"
  assert source.count(comparator)==1
  source=source.replace(comparator,"pair['sameResult'] = normalize(pair['selected']) == normalize(pair['oneWrite'])")
  (d/'previous.py').write_text(source)
  sp.run([sys.executable,d/'previous.py',cov,sel,edit,o/'prior-effects.json.gz'],check=True)
 def must():
  sp.run([sys.executable,o/'required_mixed.py',cov,d/'stage/local/lean/tests/fixtures',edit,o/'mandatory-mixed.json'],check=True)
 with concurrent.futures.ThreadPoolExecutor(4) as workers:
  jobs=[workers.submit(f) for f in (normal,installed,prior,must)]
  for j in jobs:j.result()
if __name__=="__main__":
 parser=argparse.ArgumentParser(description="Compare the selected 18a native against the sealed mixed-block candidate")
 parser.add_argument("editor",type=Path)
 args=parser.parse_args()
 with tempfile.TemporaryDirectory(prefix="mixed-block-replay-") as tmp:
  d=Path(tmp); output=d/"packet";output.mkdir()
  source=args.editor.resolve()
  if source.suffix==".zst":
   with (d/"editor").open("wb") as dest:sp.run(["zstd","-qdc",source],stdout=dest,check=True)
  else:shutil.copyfile(source,d/"editor")
  (d/"editor").chmod(0o555)
  shutil.copy(here/"required_mixed.py",output)
  setup()
  both("74a206848bb27d4897bb98225b56bb5916509916","5a55eeee92ded6f165c7e4ee74a17791fd50ed72b5aa29359b654f2f306a5342")
  for name in ("suite","corpus","paired","prior-effects"):
   assert load(output/(name+".json.gz"))==load(here/(name+".json.gz")),name
  assert json.loads((output/"mandatory-mixed.json").read_text())==json.loads((here/"mandatory-mixed.json").read_text())
