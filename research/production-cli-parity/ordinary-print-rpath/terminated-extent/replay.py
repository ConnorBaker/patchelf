import argparse,ast,concurrent.futures,hashlib,json,os,struct,subprocess,sys
from pathlib import Path
a=argparse.ArgumentParser()
for n in ('lean','runner','fixtures','cpp','parent','out'): a.add_argument('--'+n,type=Path,required=True)
args=a.parse_args(); d=args.out.resolve();d.mkdir(exist_ok=True)
vm=[args.lean,'--run',args.runner.resolve()];cpp=[args.cpp];base=[args.parent]
def sha(bs):return hashlib.sha256(bs).hexdigest()
def run(cmd):
 r=subprocess.run(cmd,capture_output=True)
 return [r.returncode,r.stdout.decode('utf8','backslashreplace'),r.stderr.decode('utf8','backslashreplace')]
astroot=ast.parse((args.fixtures/'generate.py').read_text())
probe=next(ast.literal_eval(x.value) for x in astroot.body if isinstance(x,ast.Assign) and getattr(x.targets[0],'id',None)=='probe')
def guest(path):
 r=run([sys.executable,'-c',probe,path])
 return json.loads(r[1]) if r[0]==0 else r
def mix(case):
 name,forced=case;src=(args.fixtures/(name+'.so')).resolve();before=sha(src.read_bytes());prefix=['--force-rpath'] if forced else []
 records=[]; initial=run([*vm,'--print-rpath',src]); assert initial==[0,'/old\n',''],initial
 for who,cmd in [('parent',base),('cpp',cpp),('candidate',vm)]:
  for order,ops in enumerate([['--set-rpath','/x'],['--print-rpath','--set-rpath','/x'],['--set-rpath','/x','--print-rpath']]):
   output=d/f'{name}-{forced}-{who}-{order}.so';output.write_bytes(b'sentinel')
   called=run([*cmd,*prefix,*ops,'--output',output,src]);result=dict(editor=who,order=order,result=called,sha=sha(output.read_bytes()),sentinel=output.read_bytes()==b'sentinel')
   if called[0]==0:
    result['reopen']=run([*vm,'--print-rpath',output])
    result['loader']=guest(output)
   records.append(result)
 assert sha(src.read_bytes())==before
 return dict(file=name,forced=forced,source=before,originalGuest=guest(src),originalPrint=initial,runs=records)
def extents():
 b=(args.fixtures/'opaque.so').read_bytes();ph=struct.unpack_from('<Q',b,32)[0];sh=struct.unpack_from('<Q',b,40)[0]
 ps,pn,ss,sn=struct.unpack_from('<4H',b,54)
 dy=next(ph+i*ps for i in range(pn) if struct.unpack_from('<I',b,ph+i*ps)[0]==2)
 sec=next(sh+i*ss for i in range(sn) if struct.unpack_from('<I',b,sh+i*ss+4)[0]==6)
 pos=struct.unpack_from('<Q',b,dy+8)[0];stop=next(o+16 for o in range(0,1933,16) if struct.unpack_from('<Q',b,pos+o)[0]==0)
 rows=[]
 def check(label,z):
  p=d/(label+'.so');p.write_bytes(z)
  rows.append(dict(label=label,source=sha(z),candidate=run([*vm,'--print-rpath',p]),cpp=run([*cpp,'--print-rpath',p])))
 for style in ['program','section']:
  for tail in [-16,-1,0,1,15,16]:
   z=bytearray(b);n=stop+tail
   if style=='program':struct.pack_into('<QQ',z,dy+32,n,n)
   else:struct.pack_into('<Q',z,dy+32,0);struct.pack_into('<Q',z,sec+32,n)
   check(style+str(tail),z)
 z=bytearray(b);other=next(ph+i*ps for i in range(pn) if struct.unpack_from('<I',z,ph+i*ps)[0]==4);z[other:other+ps]=z[dy:dy+ps];check('duplicate-runtime',z)
 z=bytearray(b);struct.pack_into('<QQ',z,dy+32,len(b)+1,len(b)+1);check('outside-runtime',z)
 z=bytearray(b);struct.pack_into('<Q',z,dy+32,0);struct.pack_into('<Q',z,sec+32,len(b)+1);check('outside-linked',z)
 return rows
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
 x=ex.submit(extents);m=list(ex.map(mix,[(k,f) for k in ['baseline','opaque'] for f in [False,True]]));e=x.result()
(d/'replay.json').write_text(json.dumps(dict(mixed=m,extents=e),indent=2)+'\n')
