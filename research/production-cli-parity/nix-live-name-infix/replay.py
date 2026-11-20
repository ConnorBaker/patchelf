import argparse,gzip,hashlib,json,os,pathlib,signal,subprocess
p=argparse.ArgumentParser()
for k in ['lean','parent','fixtures','out']:p.add_argument('--'+k,type=pathlib.Path,required=True)
a=p.parse_args();h=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=json.loads((h/'report.json').read_text());index=json.loads(gzip.decompress((h/'parent-source-index.json.gz').read_bytes()))
for n,x in index.items():
 q=pathlib.Path(*n.split('.'));assert sha(a.parent/q.with_suffix('.lean'))==x['source_sha256'],n
 for e,d in x['facets'].items():assert sha(a.parent/'.lake/build/lib/lean'/q.with_suffix(e))==d,(n,e)
for n,d in r['inputs'].items():assert sha(a.fixtures/n)==d['sha256'],n
a.out.mkdir(parents=True);out=a.out.resolve();env={k:os.environ[k]for k in ['PATH','LC_ALL']if k in os.environ}
env['LEAN_PATH']=':'.join(map(str,[out,a.parent/'.lake/build/lib/lean',a.parent/'.lake/packages/Cli/.lake/build/lib/lean']))
records=[]
def run(cmd):
 c=subprocess.Popen(list(map(str,cmd)),env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True)
 try:s,e=c.communicate(timeout=55)
 except BaseException:os.killpg(c.pid,signal.SIGKILL);c.wait();raise
 row=dict(command=list(map(str,cmd)),exit=c.returncode,stdout=s,stderr=e);records.append(row)
 (out/'records.json').write_text(json.dumps(records,indent=2)+'\n');assert c.returncode==0,row
 return s
for n in ['LiveNameInfix','LinkedNames','Outside','Audit']:
 run([a.lean,'-j1','-DwarningAsError=true','-o',out/(n+'.olean'),h/(n+'.lean')])
 run([a.lean,'--deps',h/(n+'.lean')])
assert run([a.lean,'--run',h/'LinkedNames.lean',*[a.fixtures/n for n in r['inputs']]])==(h/'fixtures.log').read_text()
hash_=r['hash'].encode()
for n,same in [('whole','false'),('suffix','true')]:
 original=a.fixtures/(n+'-stage.so');b=bytearray(original.read_bytes());pos=b.index(hash_);b[pos]=ord('x')
 target=out/(n+'-one-byte.so');target.write_bytes(b)
 assert sha(target)==r['one_byte_controls'][n]['sha256']
 assert hash_ not in b
 assert run([a.lean,'--run',h/'Outside.lean',original,target,same])==(h/('outside-'+n+'.log')).read_text()
for n,d in r['inputs'].items():assert sha(a.fixtures/n)==d['sha256'],n
print('PASS: actual linked lookups, contiguous-file theorem, six files and two one-byte controls')
