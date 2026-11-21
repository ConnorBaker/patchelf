#!/usr/bin/env python3
import argparse,tempfile,pathlib,subprocess,os,gzip,json,hashlib,struct,shutil
P=pathlib.Path;h=lambda b:hashlib.sha256(b).hexdigest();ap=argparse.ArgumentParser();ap.add_argument('--base',type=P,required=True);ap.add_argument('--sdk',type=P,required=True);ap.add_argument('--repo',type=P,required=True);a=ap.parse_args();here=P(__file__).resolve().parent;ledger=json.loads(gzip.decompress((here/'baseline.json.gz').read_bytes()))
for n,r in ledger.items():
 p=a.base/P(*n.split('.'));assert h(p.with_suffix('.lean').read_bytes())==r['source'];assert h(p.with_suffix('.olean').read_bytes())==r['artifact']
 for x,v in r['facets'].items():assert h(P(str(p)+x).read_bytes())==v
with tempfile.TemporaryDirectory(prefix='i386-osabi-')as td:
 w=P(td);lib=w/'lean';lib.mkdir();(w/'version').write_bytes((a.base.parent.parent/'version').read_bytes() if (a.base.parent.parent/'version').exists() else b'0.18.0\n')
 for f in a.base.rglob('*'):
  if f.is_file():q=lib/f.relative_to(a.base);q.parent.mkdir(parents=True,exist_ok=True);q.symlink_to(f.resolve())
 for n in ['Patchelf/CLI/Flags','Patchelf/Main']:
  p=lib/(n+'.lean');b=p.read_bytes();p.unlink();p.write_bytes(b)
  for ext in ['.olean','.olean.private','.olean.server','.ir']:
   p=lib/(n+ext)
   if p.is_symlink():p.unlink()
 subprocess.run(['patch','-p1','-i',str(here/'candidate.patch')],cwd=lib,check=True,capture_output=True);env=os.environ.copy();env['LEAN_PATH']=str(lib);env['PATH']=str(a.sdk)+':'+env.get('PATH','')
 for n in ['Patchelf/CLI/Flags','Patchelf/Main']:subprocess.run([a.sdk/'lean','-o',n+'.olean',n+'.lean'],cwd=lib,env=env,check=True)
 source=subprocess.check_output(['git','-C',str(a.repo),'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386']);(w/'i386').write_bytes(source);sh=struct.unpack_from('<I',source,32)[0];ss,sn=struct.unpack_from('<HH',source,46)
 for off in [7,8]:
  b=bytearray(source);owner=27;p=sh+owner*ss;struct.pack_into('<IIII',b,p+4,8,2,0x8048000+off,0);struct.pack_into('<I',b,p+20,1)
  for i in range(sn):
   r=struct.unpack_from('<10I',b,sh+i*ss)
   if r[1]not in[2,11]:continue
   for q in range(r[4],r[4]+r[5],16):
    if struct.unpack_from('<I',b,q+4)[0]==0x80484ac:struct.pack_into('<II',b,q+4,0x8048000+off,1);struct.pack_into('<H',b,q+14,owner)
  (w/f'object{off}').write_bytes(b)
 rows=[]
 for name in ['i386','object7','object8']:
  for mode in ['plain','forced']:rows.append((name+'-'+mode,['--set-os-abi','linux','--set-rpath','$ORIGIN/libs']+(['--force-rpath']if mode=='forced'else[]),name))
 for label,ops in [('order',['--set-rpath','$ORIGIN/libs','--set-os-abi','linux']),('prints',['--print-os-abi','--set-os-abi','linux','--print-rpath','--set-rpath','$ORIGIN/libs']),('unknown',['--set-rpath','$ORIGIN/libs','--set-os-abi','NotAnABI']),('empty',['--set-os-abi','linux','--set-rpath','']),('abi-only',['--set-os-abi','linux']),('path-only',['--set-rpath','$ORIGIN/libs']),('object7-abi-only',['--set-os-abi','linux'])]:rows.append((label,ops,'object7'if label=='object7-abi-only'else'i386'))
 for phase,prefix in [('baseline',a.base),('guarded',lib)]:
  lines=[]
  for label,ops,src in rows:
   out=w/('out-'+label);out.write_bytes(b'sentinel');out.chmod(0o640);lines.append(label+'\t'+'\t'.join(ops+['--output',str(out),str(w/src)]))
  manifest=w/'cases.tsv';manifest.write_text('\n'.join(lines)+'\n');env['LEAN_PATH']=str(prefix);r=subprocess.run([a.sdk/'lean','--run',here/'Batch.lean',manifest],cwd=w,env=env,text=True,capture_output=True,check=True);want=json.loads((here/'results.json').read_text())[phase];assert(r.stdout,r.stderr)==(want['stdout'],want['stderr']),(phase,r.stdout,r.stderr)
  for label,_,_ in rows:
   p=w/('out-'+label);b=p.read_bytes();actual={'sha256':h(b),'bytes':len(b),'sentinel':b==b'sentinel','mode':oct(p.stat().st_mode&511),'abi':b[7]if len(b)>8 else None};assert actual==want['outputs'][label],(phase,label,actual)
  print(phase,'13 exact normal runFlags cases PASS')
 print('PASS; scratch auto-removed; no native build')
