import argparse, gzip, hashlib, json, os, pathlib, signal, subprocess
p=argparse.ArgumentParser()
for k in ['lean','parent','shared','copied','out']: p.add_argument('--'+k,type=pathlib.Path,required=True)
a=p.parse_args(); h=pathlib.Path(__file__).resolve().parent
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
r=json.loads((h/'report.json').read_text()); index=json.loads(gzip.decompress((h/'parent-source-index.json.gz').read_bytes()))
for n,x in index.items():
 q=pathlib.Path(*n.split('.')); assert sha(a.parent/q.with_suffix('.lean'))==x['source_sha256'],n
 for e,d in x['facets'].items(): assert sha(a.parent/'.lake/build/lib/lean'/q.with_suffix(e))==d,(n,e)
for n in ['shared','copied']: assert sha(getattr(a,n))==r['inputs'][n]['sha256'],n
a.out.mkdir(parents=True); out=a.out.resolve(); env={k:os.environ[k] for k in ['PATH','LC_ALL'] if k in os.environ}
env['LEAN_PATH']=':'.join(map(str,[out,a.parent/'.lake/build/lib/lean',a.parent/'.lake/packages/Cli/.lake/build/lib/lean']))
records=[]
def run(cmd):
 child=subprocess.Popen(list(map(str,cmd)),stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,env=env,start_new_session=True)
 try: stdout,stderr=child.communicate(timeout=55)
 except BaseException:
  os.killpg(child.pid,signal.SIGKILL);child.wait();raise
 row=dict(command=list(map(str,cmd)),exit=child.returncode,stdout=stdout,stderr=stderr);records.append(row)
 (out/'records.json').write_text(json.dumps(records,indent=2)+'\n');assert child.returncode==0,row
 return stdout
for n in ['Designation','Audit']:
 run([a.lean,'-j1','-DwarningAsError=true','-o',out/(n+'.olean'),h/(n+'.lean')])
 run([a.lean,'--deps',h/(n+'.lean')])
text=run([a.lean,'--run',h/'Designation.lean',a.shared,a.copied])
assert text==(h/'pair.log').read_text()
for n in ['shared','copied']: assert sha(getattr(a,n))==r['inputs'][n]['sha256']
print('PASS: source-bound actual pair, positive laws and standard-axiom audit')
