from pathlib import Path
import subprocess as sp,tarfile,io,json,hashlib,sys,importlib.util,gzip
D=Path(__file__).parent;R=Path(sys.argv[1]);P='research/production-cli-parity/provider-name-retention';root=D/'provider';root.mkdir(exist_ok=True);c=root/'cases';c.mkdir(exist_ok=True)
def blob(ref,p):return sp.check_output(['git','-C',R,'show',ref+':'+p])
def sha(b):return hashlib.sha256(b).hexdigest()
a='6b28846048289650190e9687cf5dd21d389a93d5';b='cf02e9f07a9f352b00203a26baeb2dcd54a51428';part='5b46395ae41875aaae0e4e4a6dc8d2a4108308d1'
with tarfile.open(fileobj=io.BytesIO(blob(a,P+'/fixtures.tar.gz'))) as t:t.extractall(c,filter='data')
for n in ['grid.py','makecase.py']:(root/n).write_bytes(blob(a,P+'/'+n))
sp.run([sys.executable,root/'grid.py'],check=True);sys.path.insert(0,str(root));from makecase import extra,manifest
extra(root);manifest(root,'actual')
(root/'generate.py').write_bytes(blob(b,P+'/original-group/generate.py'));from generate import generate
special=root/'special';special.mkdir(exist_ok=True);generate(R,special)
expected=json.loads(blob(b,P+'/original-group/grid.json'));rows=[]
for line in (root/'actual.tsv').read_text().splitlines():
 k,*args=line.split('\t');rows.append((k,args,expected[k]))
for k in ['coherent-29','coherent-30','coherent-31','partial-29','partial-30','partial-31']:
 rows.append(('special-'+k,['--set-rpath','$ORIGIN/b','--replace-needed','libchoice.so','VER_2','--output','DEST',str(special/k)],None))
inputs=json.loads(blob(part,P+'/partial/inputs.json'));(root/'partial').mkdir(exist_ok=True)
base=(c/'6ffffefc.linked').read_bytes()
for n,diffs in inputs.items():
 bs=bytearray(base)
 for i,x in diffs:bs[i]=x
 (root/'partial'/n).write_bytes(bs)
for n,r in json.loads(blob(part,P+'/partial/cases.json'))['trial'].items():rows.append(('partial-'+n,[*r['args'],'DEST',str(root/'partial'/r['source'])],None))
result={}
for ed,exe in [('candidate',D/'native'),('previous',D/'previous')]:
 outdir=root/ed;outdir.mkdir(exist_ok=True)
 for k,args,e in rows:
  args=list(args);dest=outdir/k;dest.write_bytes(b'SENTINEL');dest.chmod(0o640);args[-2]=str(dest)
  bs=Path(args[-1]).read_bytes();r=sp.run([exe,*args],capture_output=True);out=dest.read_bytes()
  rec=dict(status=r.returncode,stdout=r.stdout.decode(errors='replace'),stderr=r.stderr.decode(errors='replace'),output=sha(out),mode=oct(dest.stat().st_mode&0o777),source=sha(bs),argv=args[:-2]+['DEST',Path(args[-1]).name])
  assert Path(args[-1]).read_bytes()==bs
  if r.returncode:assert out==b'SENTINEL' and rec['mode']=='0o640'
  if not k.startswith('special-'):
   matrix=json.loads(gzip.decompress((D/'provider-expected.json.gz').read_bytes()));group=('next'if ed=='candidate'else'base')+('22'if k.startswith('partial-')else'51');key=k[8:]if k.startswith('partial-')else k;e=matrix[group][key]
  if e:
   assert (rec['status'],rec['output'],rec['mode'],rec['stderr'].replace(str(root),'$STAGE').splitlines(),rec['source'])==(e['status'],e['output'],e['mode'],e['diagnostic'],e['source']),(k,rec,e)
  result[ed+'/'+k]=rec
(D/'provider-native.json').write_text(json.dumps(result,indent=2)+'\n')
changes=[]
for k,_,_ in rows:
 x=result['previous/'+k];y=result['candidate/'+k]
 if (x['status'],x['output'],x['stderr'])!=(y['status'],y['output'],y['stderr']):changes.append((k,x['status'],y['status'],y['output']))
print('PASS',len(rows),'cases x2;51 final VM cases exact; changes',json.dumps(changes))
