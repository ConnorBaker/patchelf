import sys,os,pathlib,hashlib,subprocess,json
t,s=map(pathlib.Path,sys.argv[1:])
cases=['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2','different','short','blocked','empty','invalid','marked-cache']
cfg=[(n,'libfoo.so')for n in cases]+[('marked-cache','absent.so')]
records={}
for tag in ['base','candidate']:
 d=t/tag;driver=t/(tag+'-cases.lean')
 prog=['import Patchelf.Main','#eval (do']
 for i,(n,key) in enumerate(cfg):
  out=t/f'{tag}-{i}.out';out.write_bytes(b'SENTINEL');out.chmod(0o640)
  prog.append('  let rc ← _root_.main '+json.dumps(['--remove-needed',key,'--output',str(out),str(t/n)])+'\n  IO.println ("status " ++ toString rc)')
 driver.write_text('\n'.join(prog+['  pure () : IO Unit)']))
 r=subprocess.run([s/'lean',driver],env={**os.environ,'LEAN_PATH':str(d)},capture_output=True,text=True,check=True)
 status=[int(x.split()[-1])for x in r.stdout.splitlines()if x.startswith('status ')];assert len(status)==len(cfg),r
 records[tag]=[dict(input=n,remove=k,rc=rc,sha=hashlib.sha256((t/f'{tag}-{i}.out').read_bytes()).hexdigest(),mode=(t/f'{tag}-{i}.out').stat().st_mode & 511)for i,((n,k),rc)in enumerate(zip(cfg,status))]
 (t/(tag+'-errors.log')).write_text(r.stderr)
 (t/(tag+'-stdout.log')).write_text(r.stdout.replace(str(t),'<run>').replace(tag+'-','tier-'))
assert records['base']==records['candidate']
for k in ['errors','stdout']:
 assert (t/f'base-{k}.log').read_bytes()==(t/f'candidate-{k}.log').read_bytes()
(t/'literal.json').write_text(json.dumps(records['candidate'],indent=2)+'\n')
print('Matched',len(cfg),'actual ordinary REMOVE writes/refusals')
