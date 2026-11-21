from pathlib import Path
import json,subprocess as sp,hashlib,os,time,ast,struct
D=Path(__file__).parent;h=lambda b:hashlib.sha256(b).hexdigest()
mod=ast.parse((D/'packet/mixed.py').read_text());node=next(n for n in mod.body if isinstance(n,ast.FunctionDef) and n.name=='observe');exec(compile(ast.Module(body=[node],type_ignores=[]),'observe','exec'))
res={'editors':{},'sources':{},'cases':{}};root=D/'retention-native';root.mkdir(exist_ok=True)
for name in ['versym','equal','disjoint','both-b','busy','allbusy','watched','import','already','hidden','lowbits','slot-one','same-request','distinct-request']:
 mask=name in ['import','already','hidden','lowbits','slot-one','same-request','distinct-request'];src=D/('masks' if mask else 'retention')/name;b=src.read_bytes();res['sources'][name]={'sha256':h(b),'size':len(b),'versions_501c':b[0x501c:0x5020].hex(),'reads':observe(b)}
 raw=D/'masks'/('lowtext' if name=='lowbits' else 'slottext' if name.endswith('-request') else 'text')
 operand='@'+str(raw) if mask else '$ORIGIN/a'
 for ed in ['candidate','previous']:
  exe=D/('native' if ed=='candidate' else 'previous');res['editors'][ed]=h(exe.read_bytes());outdir=root/ed;outdir.mkdir(exist_ok=True)
  for order in ['path-first','provider-first']:
   out=outdir/(name+'.'+order);out.write_bytes(b'sentinel');out.chmod(0o640);os.utime(out,ns=(10**9,10**9))
   a=['--set-rpath',operand];z=['--replace-needed','libchoice.so','VER_2'];argv=a+z if order=='path-first' else z+a
   start=time.monotonic();r=sp.run([exe,*argv,'--output',out,src],capture_output=True);elapsed=time.monotonic()-start;data=out.read_bytes();st=out.stat()
   row={'status':r.returncode,'stdout':r.stdout.decode(errors='replace'),'stderr':r.stderr.decode(errors='replace'),'sha256':h(data),'size':len(data),'mode':oct(st.st_mode&0o777),'mtime_ns':st.st_mtime_ns,'seconds':elapsed,'source_unchanged':src.read_bytes()==b,'versions_501c':data[0x501c:0x5020].hex(),'argv':argv}
   assert row['source_unchanged']
   if r.returncode:row['untouched']=data==b'sentinel' and st.st_mode&0o777==0o640 and st.st_mtime_ns==10**9;assert row['untouched']
   else:row['reads']=observe(data)
   res['cases']['/'.join([name,ed,order])]=row
  x=res['cases']['/'.join([name,ed,'path-first'])];y=res['cases']['/'.join([name,ed,'provider-first'])];assert (x['status'],x['sha256'],x['stderr'])==(y['status'],y['sha256'],y['stderr'])
(D/'retention-native.json').write_text(json.dumps(res,indent=2)+'\n')
for name in res['sources']:
 a=res['cases'][name+'/previous/path-first'];b=res['cases'][name+'/candidate/path-first'];print(name,a['status'],b['status'],a['versions_501c'],b['versions_501c'],b['sha256'],repr(b['stderr']))
