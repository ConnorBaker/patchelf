"""Run the source-qualified edit once per package and resolve real moved providers."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, struct, subprocess as run, sys, tempfile
q=argparse.ArgumentParser()
for a in ('editor','helpers','lean','runner'):q.add_argument('--'+a,type=Path,required=True)
a=q.parse_args();a.editor=a.editor.resolve();sys.path.insert(0,str(a.helpers.resolve()));sys.dont_write_bytecode=True
from installed_bash import NEW, ORIGINAL, paths, dynamic
sha=lambda b:hashlib.sha256(b).hexdigest()
inputs=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
original=inputs.read_bytes();assert sha(original)==ORIGINAL
[[kind,prior]]=paths(original);assert kind==29
def rows(image):
 table,_=dynamic(image); idx=next(i for i,r in enumerate(table) if r[1]==0)
 return table[:idx],table[idx:]
with tempfile.TemporaryDirectory(prefix='tag-only-bash-')as tmp:
 root=Path(tmp);pkg=root/'pkg';(pkg/'bin').mkdir(parents=True);(pkg/'lib').mkdir();ext=root/'external';ext.mkdir()
 for n in ['libdl.so.2','libc.so.6']:
  for directory in [ext,pkg/'lib']:shutil.copyfile(Path(prior)/n,directory/n)
 b=bytearray(original);live,tail=rows(b);assert tail[1][1]==0;idx=next(r[2]for r in live if r[1]==29)
 struct.pack_into('<QQ',b,tail[0][0],29,idx);src=root/'duplicate';src.write_bytes(b)
 def edit(label,f,flags):
  out=root/label;run.run([a.editor,*flags,'--output',out,f],check=True,capture_output=True);return out
 force=['--force-rpath','--set-rpath',NEW]
 initial=edit('set',src,['--set-rpath',NEW]);forced=edit('once',initial,force);twice=edit('twice',forced,force)
 removed=edit('removed',initial,['--remove-rpath']);one=edit('normalized',removed,force)
 def apply(label,f,ok):
  o=root/label;o.write_bytes(b'unpublished');r=run.run([a.lean,'--run',a.runner,f,NEW,o],capture_output=True)
  assert (r.returncode==0)==ok,(f,r.stderr,r.stdout);assert ok or o.read_bytes()==b'unpublished'
  return o,r.stderr.decode().strip()
 out,_=apply('one-emit',initial,True);x,y=initial.read_bytes(),out.read_bytes()
 idxs=[r[0] for r in rows(x)[0] if r[1]==29]
 assert len(x)==len(y) and [i for i,(m,n) in enumerate(zip(x,y)) if m!=n]==idxs
 assert rows(x)[1]==rows(y)[1]
 assert rows(y)[0]==[(off,15 if k==29 else k,n) for off,k,n in rows(x)[0]]
 already,_=apply('already',out,True);assert already.read_bytes()==y
 controls={};d=bytearray(x);rpaths=[r for r in rows(x)[0] if r[1] in (15,29)]
 assert len(rpaths)==2
 for label,origin in [('absent',removed),('last-other',None)]:
  if origin is None:
   (p,_,k),(s,_,j)=rpaths;struct.pack_into('<QQ',d,p,29,j);struct.pack_into('<QQ',d,s,15,k)
   origin=root/'reversed';origin.write_bytes(d)
  _,msg=apply(label+'-result',origin,False);controls[label]={'paths':paths(origin.read_bytes()),'reason':msg}
 moved=root/'moved';pkg.rename(moved);exe=moved/'bin/bash'
 def observe(path):
  bb=path.read_bytes();exe.write_bytes(bb);exe.chmod(0o755)
  obs={}
  for key,env in [('clean',{}),('competing',{'LD_LIBRARY_PATH':str(ext)})]:
   env.update(LC_ALL='C')
   v=run.check_output([exe,'--noprofile','--norc','-c','printf %s "$BASH_VERSION"'],env=env).decode();assert v=='5.3.20(1)-release'
   trace=run.check_output([exe],env=env|{'LD_TRACE_LOADED_OBJECTS':'1'}).decode()
   ids={}
   for n in ['libdl.so.2','libc.so.6']:
    actual=Path(re.search(r'^\s*'+re.escape(n)+r' => (.*?) \(',trace,re.M)[1]).resolve()
    if actual.is_relative_to(root):ids[n]='<root>/'+str(actual.relative_to(root))
    else:ids[n]=str(actual)
   obs[key]=ids
  return dict(size=len(bb),sha256=sha(bb),paths=paths(bb),providers=obs)
 rec={f.name:observe(f)for f in [initial,forced,out,twice,one,removed]}
 for k in [out.name,twice.name,one.name]:
  for g in rec[k]['providers'].values():assert all(v=='<root>/moved/lib/'+n for n,v in g.items())
 assert sha(inputs.read_bytes())==ORIGINAL and src.read_bytes()==b
 print(json.dumps(dict(source=ORIGINAL,duplicate=sha(b),candidate=rec,controls=controls,
     changed_tag_words=idxs,changed_bytes=len(idxs),already_good_identity=True),indent=2))
