from pathlib import Path
import concurrent.futures,subprocess,hashlib,json,os,sys
d=Path(sys.argv[1]);w=d/'cases';sdk=Path(os.environ['PROOF_SDK']);editor={'base':d.parent/'previous','new':d.parent/'native'};h=lambda x:hashlib.sha256(x).hexdigest()
g={};exec(subprocess.check_output(['git','show','cb90a9b7e6edc21a3c260da3e612a50a451c4f40:research/production-cli-parity/cli-completeness-5df/effective-nodeflib/duplicates.py']).decode().split('def main():')[0],g)
table=g['tables']
def observation(bs):
 _,_,_,l,r,_=table(bs)
 return {'linked':[(k,v) for k,v,_ in l[0] if k in [0x6ffffffb,21]],'mapped':[(k,v) for k,v,_ in r[0] if k in [0x6ffffffb,21]]}
jobs=[(name,['--no-default-lib'])for name in sorted(f.name for f in w.iterdir() if f.name.startswith(('ppcle-','ppcbe-','mips-')))]
jobs += [(f,argv)for f in ['mips','ppcle','ppcbe']for argv in [['--add-debug-tag','--no-default-lib'],['--no-default-lib','--add-debug-tag']]]
def run(item):
 i,(name,flags)=item;b=(w/name).read_bytes();outs={}
 for version in ['base','new']:
  dst=w/(version+'-out-'+str(i));dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
  r=subprocess.run([editor[version],*flags,'--output',dst,w/name],env=dict(os.environ,LEAN_PATH=str(d/version)),capture_output=True)
  ob=dst.read_bytes()
  outs[version]=dict(status=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.hex(),digest=h(ob),mode=oct(dst.stat().st_mode&0o777),rows=observation(ob) if ob.startswith(b'\x7fELF') else None)
 assert outs['base']==outs['new'],(name,flags,outs)
 a=outs['new']
 if a['status']:
  assert ((name=='ppcbe' and len(flags)==2) or (name=='ppcbe-watch-conflict' and b'flags overlap retained ELF data' in bytes.fromhex(a['stderr']))) and a['digest']==h(b'SENTINEL') and a['mode']=='0o640',(name,flags,a)
 if a['status']==0 and flags==['--no-default-lib']:
  previous=[v for k,v in observation(b)['linked']if k==0x6ffffffb]
  want=[(v|0x800 if j in {0,len(previous)-1} else v) for j,v in enumerate(previous)] or [0x800]
  for vals in a['rows'].values():assert [v for k,v in vals if k==0x6ffffffb]==want
 return {'specimen':name,'source':h(b),'before':observation(b),'flags':flags,**a}
with concurrent.futures.ThreadPoolExecutor(max_workers=4)as pool:records=list(pool.map(run,enumerate(jobs)))
(w/'commands.json').write_text(json.dumps(records,indent=2)+'\n')
print('Identical outcomes, full output bytes and linked/mapped flags+debug',len(records))
