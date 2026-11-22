from paired import *
import runpy,struct
area=r/'research/production-cli-parity/add-rpath-composition';common=area/'role-transfer/common-index'
lib=runpy.run_path(str(common/'replay.py'));api=lib['base'];w=d/'verified-roles';lib['generate'](w)
for f in ['aligned','missing','libpkgdep.so']:assert suite.digest(w/f)==suite.digest(d/'roles'/f)
for nm in ['alias0','alias1']:shutil.copyfile(d/'alias'/nm,w/nm)
def run(args):return sp.run(args,capture_output=True,env={k:v for k,v in os.environ.items() if not k.startswith('LD_')},timeout=15)
def guest(f,alias):
 code="import ctypes as c,sys;l=c.CDLL(sys.argv[1]);print("+("c.c_ubyte.in_dll(l,'value').value" if alias else 'l.value()')+")"
 z=run([sys.executable,'-IS','-c',code,f]);return [z.returncode,z.stdout.decode(),z.stderr.decode().replace(str(w),'$PACKAGE')]
res={}
for nm in ['aligned','missing','alias0','alias1']:
 f=w/nm;original=f.read_bytes();sourcehash=h(original);row={'source':sourcehash,'originalRows':api.observe(f),'originalProcess':guest(f,nm.startswith('alias'))}
 if nm.startswith('alias'):row['rawProcess']=guest(d/'alias'/(nm+'.out'),True)
 for key,editor in [('selected',selected),('upstream',kit.REFERENCE),('candidate',ed)]:
  commands={}
  for action,req in [('add','x'),('set','$ORIGIN:x')]:
   out=w/f'{nm}-{key}-{action}';out.write_bytes(b'sentinel');out.chmod(0o640);prior=out.stat();q=run([editor,'--'+action+'-rpath',req,'--output',out,f]);z=dict(status=q.returncode,stdout=q.stdout.decode(),stderr=q.stderr.decode(),sha=suite.digest(out))
   if not q.returncode:
    z.update(roles=api.observe(out),process=guest(out,nm.startswith('alias')),valueWord=list(out.read_bytes()[65256:65264]))
    if len(original)==out.stat().st_size:z['diffBytes']=[i for i,(a,b) in enumerate(zip(original,out.read_bytes()))if a!=b][:100]
   else:z['sentinel']=out.read_bytes()==b'sentinel' and out.stat().st_mtime_ns==prior.st_mtime_ns and out.stat().st_mode==prior.st_mode
   commands[action]=z
   assert h(f.read_bytes())==sourcehash
  row[key]=commands
 res[nm]=row
m=d/'relocated';w.rename(m);prior=guest(m/'aligned-candidate-add',False);(m/'libpkgdep.so').rename(m/'withdrawn');after=guest(m/'aligned-candidate-add',False)
res['moved']={'prior':prior,'after':after};assert prior[1]=='37\n' and after[0] and 'libpkgdep.so' in after[-1]
put('role-outputs.json.gz',res)
