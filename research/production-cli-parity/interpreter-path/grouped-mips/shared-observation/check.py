from pathlib import Path
import gzip,json,hashlib,re,struct,os,subprocess,sys
t=Path(sys.argv[1]).resolve();r=Path(sys.argv[2]).resolve();sdk=Path(sys.argv[3]).resolve()
sys.path.insert(0,str(r/'research/production-cli-parity/interpreter-path/foreign-load-tail/distinct-origins'))
from cases import cases
original=(t/'source').read_bytes(); w=t/'cases';w.mkdir(exist_ok=True);src=w/'source'
for name,b in cases(original):(w/name).write_bytes(b)
(w/'empty-note').write_bytes(subprocess.check_output(['git','show','b53bb498:tests/empty-note'],cwd=r))
wanted='/packages/relocated/toolchain/lib/ld.so.1';raw=w/'counted';raw.write_bytes(wanted.encode()+b'\0\xfftail')
for off,name in [(0x5c,'watched'),(0x5e,'adjacent')]:
 b=bytearray(original);b[0x7e0:0x7ed]=b[404:417]
 for pos,val in [(0x54+8,0x4007e0),(0x54+12,0x4007e0),(52+4*32+16,2048),(52+4*32+20,2048)]:struct.pack_into('<I',b,pos,val)
 struct.pack_into('<8I',b,52+10*32,0x60000099,0x840,0x400000+off,0x400000+off,1,1,4,1);(w/name).write_bytes(b)
caseset=[]
def add(label,src,args): caseset.append((label,list(map(str,args+['--output',w/(label+'.out'),w/src]))))
ip=['--set-interpreter',wanted];path=['--force-rpath','--set-rpath','$ORIGIN/lib']
for name,b in cases(original):add('grow-'+name,name,ip)
for name in ['adjacent','watched','source']:add('fit-'+name,name,['--set-interpreter','/lib/ld.xx.1'])
for name,args in [('group',ip+path),('reverse',path+ip),('group-long',ip+path[:-1]+['$ORIGIN/./lib']),('empty',['--set-interpreter','']+path),('path',path),('counted',['--set-interpreter','@'+str(raw)]+path),('print',['--print-interpreter']+ip+path),('print-rpath',['--print-rpath']+ip+path)]:add(name,'source',args)
add('empty-note','empty-note',['--set-interpreter','/lib/ld.so'])
def reset():
 for label,_ in caseset:
  f=w/(label+'.out');f.write_bytes(b'sentinel');f.chmod(0o750)
def outputs():
 return {k:[hashlib.sha256((w/(k+'.out')).read_bytes()).hexdigest(),(w/(k+'.out')).stat().st_mode&0o777] for k,_ in caseset}
reset();oldout=b'';olderr=b'';outcomes={}
for k,args in caseset:
 p=subprocess.run([t/'native',*args],capture_output=True);mark=('CASE '+k+'\n').encode();oldout+=mark+p.stdout+f'STATUS {p.returncode}\n'.encode();olderr+=mark+p.stderr;outcomes[k]=[p.returncode,p.stdout.hex(),p.stderr.decode()]
baseline=outputs();reset();cmds=w/'commands';cmds.write_text('\n'.join('\t'.join([k,*args]) for k,args in caseset));p=subprocess.run([sdk/'lean','--load-dynlib='+str(t/'posix.so'),'--run',t/'Batch.lean',cmds],capture_output=True,env={**os.environ,'LEAN_PATH':str(t/'lib')});(t/'cmp.out').write_bytes(p.stdout);(t/'cmp.err').write_bytes(p.stderr);(t/'ref.err').write_bytes(olderr)
assert p.returncode==0 and p.stdout==oldout and p.stderr==olderr and outputs()==baseline, (p.returncode,p.stdout==oldout,p.stderr==olderr,[k for k in baseline if outputs()[k]!=baseline[k]])
print(len(outcomes),sum(v[0]==0 for v in outcomes.values()),sum(v[0]!=0 for v in outcomes.values()));(t/'case-results.json').write_text(json.dumps({k:[*v,*baseline[k]] for k,v in outcomes.items()},indent=2))
