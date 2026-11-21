import pathlib as pl,os,sys,subprocess,hashlib,json,struct
D,P,T=map(pl.Path,sys.argv[1:4]); sdk=pl.Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
h=lambda b:hashlib.sha256(b).hexdigest()
test=(D/'prepared-cache').read_bytes()
for n,v in [('stale',test.replace(b'?$ORIGIN/libs',b'?$ORIGIN/else')),('exact',test.replace(b'?$ORIGIN/libs',b'=/origin/libs'))]: (D/n).write_bytes(v)
rows=[]
def case(n,fn,flags,edit):
 inp=D/fn; out=D/(n+'.'+edit+'.result');out.write_bytes(b'sentinel');env={**os.environ,'LEAN_PATH':str(D/'out' if edit=='new' else P/'lib')};b=inp.read_bytes()
 r=subprocess.run([sdk/'lean','--load-dynlib='+str(T/'posix.so'),'--load-dynlib='+str(T/'vm-argument.so'),'--run',T/'Public.lean',*flags,'--output',out,inp],capture_output=True,env=env)
 a=out.read_bytes(); ch=[i for i,(x,y) in enumerate(zip(b,a)) if x!=y] if r.returncode==0 and len(b)==len(a) else None
 rows.append(dict(case=n,editor=edit,source=h(b),exit=r.returncode,error=r.stderr.decode().strip(),output=h(a),size=len(a),changed=ch))
 print(n,edit,r.returncode,r.stderr.decode().strip(),h(a)[:12],flush=True)
g=['--set-rpath','$ORIGIN/libs'];f=['--force-rpath',*g]
for n,fn,args in [('convert','prepared-cache',g),('same','prepared-cache',f),('no-note','edited-gnu',g),('official','archived',g),('independent','independent',g),('stale','stale',g),('exact','exact',g),('different','prepared-cache',['--set-rpath','/changed']),('add','prepared-cache',['--add-rpath','$ORIGIN/libs']),('remove','prepared-cache',['--remove-rpath'])]:
 for ed in ['old','new']:case(n,fn,args,ed)
if rows[1]['exit']==0:
 for ed in ['old','new']:case('reverse','convert.new.result',f,ed)
(D/'public.json').write_text(json.dumps(rows,indent=2)+'\n')
