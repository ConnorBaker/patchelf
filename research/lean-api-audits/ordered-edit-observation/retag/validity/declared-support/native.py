import argparse,sys,tempfile,hashlib,struct,tarfile,json,subprocess,runpy
from pathlib import Path
sys.dont_write_bytecode=True
def digest(b):return hashlib.sha256(b).hexdigest()
def main():
 repo,work,*native=map(lambda x:Path(x).resolve(),sys.argv[1:]);work.mkdir(exist_ok=True);p=repo/'research/production-cli-parity/provider-name-retention';prior=repo/'research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-912e9c71f/provider/native.json'
 sys.path.insert(0,str(repo/'research/production-cli-parity/dual-path-provider'))
 from alias_sequence import make_package
 from retag_section_names import sections
 from replay import dynamic,paths
 pack=work/'pkg';pack.mkdir();_,sources=make_package(pack,True);raw=sources['separate'];sh,stride,_,hdrs,_,labels=sections(raw);d,n=hdrs[labels.index(b'.dynamic')][4:6];start=next(i for i,tag,_ in dynamic(raw)[0] if tag==0);pos=sh+labels.index(b'.comment')*stride+24
 assert start+16<=d+n-1
 cases={};results={}
 for k,x,size in [('clean',None,None),('tail-empty',d+n-1,0),('tail-byte',d+n-1,1),('just-after',d+n,1)]:
  b=bytearray(raw)
  if x is not None:struct.pack_into('<QQ',b,pos,x,size)
  (work/k).write_bytes(b);cases[k]=['--force-rpath','--set-rpath','old']
 c=work/'cases';c.mkdir();runpy.run_path(str(p/'original-group/generate.py'))['generate'](repo,c)
 with tarfile.open(p/'fixtures.tar.gz') as ar:b=ar.extractfile('6ffffefc.linked').read()
 (c/'6ffffefc.linked').write_bytes(b)
 runpy.run_path(str(p/'makecase.py'))['split'](work)
 for k in ['coherent-29','partial-29','split-index','split-stored']:
  (work/k).write_bytes((c/k).read_bytes());cases[k]=['--set-rpath','$ORIGIN/b','--replace-needed','libchoice.so','VER_2'] if '29' in k else ['--set-rpath','$ORIGIN/a','--replace-needed','libchoice.so','foo.so']
 a=bytearray(b)
 for off in (0x3f5c,0x6f5c):a[off]=24
 struct.pack_into('<II',a,0x6fdc,0x6ffffefa,31);(work/'pathless-split').write_bytes(a);cases['pathless-split']=['--replace-needed','libchoice.so','foo.so']
 refs=json.load(open(prior))['certified']; result={}
 for editor in native:
  sha=digest(editor.read_bytes());rows={};result[sha]=rows
  for k,argv in cases.items():
   f=work/k;b=f.read_bytes();o=work/(k+'.'+sha[:8]);o.write_bytes(b'SENTINEL')
   r=subprocess.run([editor,*argv,'--output',o,f],capture_output=True);after=o.read_bytes();assert f.read_bytes()==b
   rows[k]=dict(input=digest(b),status=r.returncode,error=r.stderr.decode().strip(),output=digest(after),sentinel=after==b'SENTINEL')
   if k in refs or k=='pathless-split':assert r.returncode==0 and digest(after)==refs.get(k,refs['pathless-split.cert']),k
   if k in ('clean','tail-byte','tail-empty','just-after') and not r.returncode:rows[k]['paths']=paths(after)
 print(json.dumps(dict(dynamicStart=d,firstNull=start,declaredEnd=d+n,commentAddedAt=d+n-1,cases=result),indent=2))
if __name__=='__main__':main()
