import subprocess,pathlib,json,hashlib,os,struct,argparse,gzip
parser=argparse.ArgumentParser()
for key in ['repo','selected','joined','cpp','out']: parser.add_argument('--'+key,type=pathlib.Path,required=True)
a=parser.parse_args();p=a.out;p.mkdir(exist_ok=False,parents=True);cpp=a.cpp
raw=subprocess.check_output(['git','-C',str(a.repo),'show','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz'])
(p/'mips.so').write_bytes(gzip.decompress(raw))
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
def call(label,exe,src,name,args):
 dst=p/(label+'-'+name);dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
 r=subprocess.run([str(exe),*args,'--output',str(dst),str(src)],capture_output=True)
 b=dst.read_bytes();row=dict(editor=label,name=name,args=args,input=src.name,inputSHA=sha(src),rc=r.returncode,stdout=r.stdout.decode(errors='replace'),stderr=r.stderr.decode(errors='replace'),outputSHA=sha(dst),sentinel=b==b'SENTINEL',mode=oct(dst.stat().st_mode&0o777))
 if r.returncode==0:
  for query in ['--print-needed','--print-rpath']:
   z=subprocess.run([str(cpp),query,str(dst)],capture_output=True);row[query]=[z.returncode,z.stdout.decode(errors='replace'),z.stderr.decode(errors='replace')]
  z=subprocess.run(['readelf','-SW',str(dst)],capture_output=True);row['cacheSection']='.note.nixos.ldcache' in z.stdout.decode()
 return row
rows=[]
for label,exe in [('cpp',cpp),('selected',a.selected),('joined',a.joined)]:
 for name,args in [('cache',['--build-resolution-cache']),('remove-absent',['--remove-needed','does-not-exist.so']),('remove-lib',['--remove-needed','libfoo.so']),('remove-cache',['--remove-needed','libfoo.so','--build-resolution-cache'])]:
  rows.append(call(label,exe,p/'mips.so',name,args))
for label,exe in [('cpp',cpp),('selected',a.selected),('joined',a.joined)]:
 for name,args in [('cached-identity',['--remove-needed','does-not-exist.so']),('cached-remove',['--remove-needed','libfoo.so'])]:
  rows.append(call(label,exe,p/'cpp-cache',name,args))
report=dict(binaries={n:{'path':str(e),'sha256':sha(e)}for n,e in [('cpp',cpp),('selected',a.selected),('joined',a.joined)]},rows=rows)
(p/'results.json').write_text(json.dumps(report,indent=2)+'\n')
for r in rows:print(r['editor'],r['name'],r['rc'],r.get('cacheSection'),r['stderr'].strip(),r.get('--print-needed'))
