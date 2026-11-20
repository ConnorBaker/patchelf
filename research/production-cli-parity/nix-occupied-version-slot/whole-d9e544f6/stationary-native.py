import argparse,ast,gzip,hashlib,json,os,stat,struct,subprocess
from pathlib import Path
P=Path
parser=argparse.ArgumentParser()
for k in ['candidate','inputs','vm','work','test-script']:parser.add_argument('--'+k,type=P,required=True)
a=parser.parse_args();D=a.work.resolve();D.mkdir(exist_ok=True);S=a.inputs.resolve();exe=a.candidate.resolve()
src=a.test_script.read_text().split("python3 - <<'PY'\n",1)[1].rsplit('\nPY',1)[0]
probe=next(ast.literal_eval(node.value) for node in ast.parse(src).body if isinstance(node,ast.Assign) and any(isinstance(n,ast.Name) and n.id=='probe' for n in node.targets))
def H(b):return hashlib.sha256(b).hexdigest()
def call(c,env=None):
 r=subprocess.run(list(map(str,c)),env=env,capture_output=True);return {'rc':r.returncode,'stdout':r.stdout.decode(),'stderr':r.stderr.decode()}
def ph(f):
 b=f.read_bytes();off=struct.unpack_from('<Q',b,32)[0];ent,count=struct.unpack_from('<HH',b,54);g=[struct.unpack_from('<IIQQQQQQ',b,off+i*ent) for i in range(count)];return {'offset':off,'entrySize':ent,'roles':g,'opaque':[(p,b[p[2]:p[2]+p[5]].hex())for p in g if p[0]==0x6fffffb0]}
def guest(f):return call(['python3','-c',probe,f])
def strip(f):
 q=f.with_suffix('.stripped');r=call(['strip','--strip-debug','-o',q,f]);assert r['rc']==0;return q
vm=json.loads(gzip.decompress(a.vm.read_bytes()) if a.vm.suffix==".gz" else a.vm.read_bytes());rows=[];srcs={};sent=b'preserved destination\n';dif=[]
for z in vm:
 k=z['source'];name=z['mode'];src=S/(k+'.so');before=H(src.read_bytes());original=D/(k+'-original.so');original.write_bytes(src.read_bytes());sp=strip(original)
 srcs[k]={'sha':before,'original':ph(original),'guest':guest(original),'stripped':ph(sp),'strippedGuest':guest(sp)}
 dest=D/(k+'-'+name+'.so');dest.write_bytes(sent);dest.chmod(0o640);args=[*z['args'][:-3],'--output',dest,src];env=dict(os.environ)
 if name=='env':env['PATCHELF_DEBUG']='1'
 r=call([exe,*args],env);out={'source':k,'mode':name,'request':list(map(str,args)),'call':r,'sourceUnchanged':H(src.read_bytes())==before,'sentinel':dest.read_bytes()==sent,'destMode':stat.S_IMODE(dest.stat().st_mode)}
 issues=[]
 if r['rc']!=z['exit']:issues.append('exit differs')
 if r['rc']==0:
  sp=strip(dest);out.update(finalSHA=H(dest.read_bytes()),programTable=ph(dest),guest=guest(dest),strippedProgramTable=ph(sp),strippedGuest=guest(sp))
  expect=[47,[[15 if name=='forced' else 29,'/x']]]
  if json.loads(out['guest']['stdout'])!=expect or json.loads(out['strippedGuest']['stdout'])!=expect:issues.append('live provider/path')
  if out['programTable']!=srcs[k]['original']:issues.append('stationary table or opaque bytes')
  if out['strippedProgramTable']['opaque']!=srcs[k]['stripped']['opaque']:issues.append('stripped opaque differs from corresponding original')
  if out['finalSHA']!=z['sha']:issues.append('VM differs')
 elif not out['sentinel'] or out['destMode']!=0o640:issues.append('destination')
 if not out['sourceUnchanged']:issues.append('input')
 if issues:dif.append([k,name,issues])
 rows.append(out)
j={'native':H(exe.read_bytes()),'vmSHA':H(a.vm.read_bytes()),'source':srcs,'results':rows,'differences':dif};(D/'result.json').write_text(json.dumps(j,indent=2)+'\n');print('stationary',len(rows),'success',sum(r['call']['rc']==0 for r in rows),'differences',dif,flush=True)
