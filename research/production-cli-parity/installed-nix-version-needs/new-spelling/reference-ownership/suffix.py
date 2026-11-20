from pathlib import Path
import hashlib,json,os,struct,subprocess,sys
import argparse
cli=argparse.ArgumentParser(description="Compare two loader-selected suffixes of the same path.")
for key in ["work","scanner","editor","upstream"]:
 cli.add_argument("--"+key,type=Path,required=True)
args=cli.parse_args()
w=args.work.resolve()
w.mkdir(parents=True)
d=w/"suffix";d.mkdir()
scanner,exe,cpp=[x.resolve() for x in [args.scanner,args.editor,args.upstream]]
name='llaxmad0fxwg9a2izaw7bid76lnrnqcl-nix-store-pgo-2.36.0pre'
needle=name[:32].encode()
(d/'provider.c').write_text('int provider(void) { return 42; }\n')
(d/'consumer.c').write_text('extern int provider(void); int answer(void){return provider();}\n')
def run(args,**kwargs):return subprocess.run(args,capture_output=True,**kwargs)
lib=d/'libprobe.so'
subprocess.run(['cc','-shared','-fPIC','-nostdlib','-Wl,-soname,libprobe.so',d/'provider.c','-o',lib],check=True)
original=d/'source.so';old='/store-candidate/'+name+'/libprobe.so'
subprocess.run(['cc','-shared','-fPIC','-nostdlib',d/'consumer.c','-L'+str(d),'-lprobe','-Wl,-rpath,'+old,'-o',original],check=True)
(d/name).mkdir();(d/name/'libprobe.so').symlink_to(lib)
def rows(b):
 h=struct.unpack_from('<16sHHIQQQIHHHHHH',b,0);p=[struct.unpack_from('<II6Q',b,h[5]+h[9]*i) for i in range(h[10])];dyn,=[x for x in p if x[0]==2];rs={}
 for i in range(dyn[2],dyn[2]+dyn[5],16):
  t,v=struct.unpack_from('<QQ',b,i)
  if not t:break
  rs[t]=(i+8,v)
 glob=rs[5][1];base,={x[2]+glob-x[3] for x in p if x[0]==1 and x[3]<=glob<x[3]+x[5]}
 return rs,base
def observe(file):
 b=file.read_bytes();r,base=rows(b);rd=lambda k:b[base+r[k][1]:b.index(0,base+r[k][1])].decode();ref=subprocess.check_output([scanner,file,name],text=True).splitlines()
 env={**os.environ,'LD_LIBRARY_PATH':str(d),'LD_DEBUG':'libs'}
 q=run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).answer())',file],env=env,cwd=d);lines=q.stderr.decode().splitlines();return {'sha':hashlib.sha256(b).hexdigest(),'hashes':b.count(needle),'scanner':ref,'needed':rd(1),'path':rd(29),'guest':[q.returncode,q.stdout.decode().strip()],'provider':[x.strip() for x in lines if 'calling init:' in x and 'libprobe.so' in x],'guesterr':lines[-2:] if q.returncode else []}
result={}
for label in ('name-only','live-hash-suffix'):
 b=bytearray(original.read_bytes());r,base=rows(b);start=b.index(needle);val=start-base if label=='live-hash-suffix' else start+len(name)+1-base
 struct.pack_into('<Q',b,r[1][0],val)
 f=d/(label+'.so');f.write_bytes(b);obs={'source':observe(f)};result[label]=obs
 assert obs['source']['hashes']==1 and obs['source']['guest']==[0,'42']
 for n,editor in [('lean',exe),('upstream',cpp)]:
  g=d/(label+'-'+n+'.so');g.write_bytes(b'sentinel')
  z=run([editor,'--set-rpath','$ORIGIN/new','--output',g,f]);item={'status':z.returncode,'stderr':z.stderr.decode(),'sentinel':g.read_bytes()==b'sentinel'};obs[n]=item
  if z.returncode:continue
  item['published']=observe(g)
  if g.read_bytes().count(needle):
   raw=g.read_bytes();bad=d/(label+'-'+n+'-scrub.so');bad.write_bytes(raw.replace(needle,b'X'+needle[1:]));item['scrub']=observe(bad)
 # Retarget to a new fitting spelling in the beginning of the old storage; select protection
 # solely from the original live NEEDED suffix. Preserve its bytes up through the terminator.
 r,base=rows(b);lo=base+r[29][1];end=b.index(0,lo);need=base+r[1][1];new=b'$ORIGIN/new\0';assert lo+len(new)<=need
 b[lo:need]=new+b'X'*(need-lo-len(new))
 fixed=d/(label+'-retained.so');fixed.write_bytes(b);obs['constructive']=observe(fixed)
 bad=d/(label+'-retained-scrub.so');bad.write_bytes(b.replace(needle,b'X'+needle[1:]));obs['constructed_scrub']=observe(bad)
 print(label,[(k,v.get('status'),v.get('guest',v.get('published',{}).get('guest')),v.get('hashes',v.get('published',{}).get('hashes'))) for k,v in obs.items()],flush=True)
(w/'suffix.json').write_text(json.dumps(result,indent=2))
