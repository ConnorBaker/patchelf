from pathlib import Path
import argparse,subprocess,hashlib,json
parser=argparse.ArgumentParser(description='Compare complete selections and record isolated process peak RSS.')
for n in ('probe','result','true','apt','python'):parser.add_argument('--'+n,type=Path,required=True)
args=parser.parse_args()
d=args.result.resolve();d.mkdir(parents=True,exist_ok=False)
check=args.probe.resolve()
root=d/'fixtures'; root.mkdir(exist_ok=True)
base=args.true.read_bytes()
files={n:getattr(args,n).resolve() for n in ('true','apt','python')}
for n,b in {'truncated-header':base[:40],'partial-SHT':base[:-3],'ident-overlap-PHT':base[:32]+(0).to_bytes(8,'little')+base[40:],'overlapping-tables':base[:40]+base[32:40]+base[48:],'ELF32-class':base[:4]+b'\1'+base[5:],'BE-order':base[:5]+b'\2'+base[6:]}.items():
  f=root/n;f.write_bytes(b);files[n]=f
out=[]
for label,p in files.items():
  r=subprocess.run([check,'compare',p],check=True,capture_output=True)
  assert r.stdout==b''
  denom=[]
  for mode in ['dense','sparse']*((3 if label=='python' else 1)):
    f=d/'time.txt'; a=subprocess.run(['/usr/bin/time','-f','%M %U %S %e','-o',f,check,mode,p],capture_output=True,check=True)
    rss,user,sys,wall=f.read_text().split()
    denom.append(dict(mode=mode,rss_kib=int(rss),cpu_user=float(user),cpu_system=float(sys),wall=float(wall),result_sha=hashlib.sha256(a.stdout).hexdigest(),status=a.stdout.decode().splitlines()[0][:100]))
  assert len(set(v['result_sha'] for v in denom))==1
  out.append(dict(fixture=label,path=str(p) if label in ['true','apt','python'] else label,size=p.stat().st_size,sha=hashlib.sha256(p.read_bytes()).hexdigest(),complete_result_and_span_trace_equal=True,trials=denom))
(d/'profile.json').write_text(json.dumps(out,indent=2)+'\n')
for c in out: print(c['fixture'],c['trials'][0]['status'],[(x['mode'],x['rss_kib']) for x in c['trials']])
