from pathlib import Path
import hashlib,gzip,json,os,shutil,struct,subprocess,sys
from profile import profile,cmd,be,d,q
def sha(data):return hashlib.sha256(data).hexdigest()
def path_at(n):
 parts=['$ORIGIN/lib'];k=0
 while len(':'.join(parts))<n:
  parts.append(f'$ORIGIN/../plugins/plugin-{k:04d}/lib');k+=1
 return ':'.join(parts)
def measure(arch,tool,n):
 root=d/'published'/arch/f'{tool}-{n}';root.mkdir(parents=True,exist_ok=True)
 src=d/('package' if arch=='amd64' else 'arm')/'usr/bin/gzip'
 archlib='x86_64-linux-gnu' if arch=='amd64' else 'aarch64-linux-gnu'
 runt=[q,'-L',d/'guest'] if arch=='amd64' else []
 loader=d/'guest/usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2' if arch=='amd64' else Path('/lib/ld-linux-aarch64.so.1')
 target_lib=(d/'guest' if arch=='amd64' else Path('/'))/'usr/lib'/archlib/'libc.so.6'
 wanted=path_at(n);ed=d/tool;payload=b'common package data\n'*8192
 def run_case(p,lib):
  p.chmod(0o755);v=subprocess.run([*runt,p,'-n','-c'],input=payload,capture_output=True);look=cmd([*runt,loader,'--list',p])
  return {'status':v.returncode,'stderr':v.stderr.decode(errors='replace'),'stdout_bytes':len(v.stdout),'compressed_sha256':sha(v.stdout),'input_bytes':len(payload),'input_sha256':sha(payload),'round_trip':v.returncode==0 and gzip.decompress(v.stdout)==payload,'private_libc':str(lib/'libc.so.6') in look[1],'linked_libc':next((s.split(' (')[0].strip() for s in look[1].splitlines() if 'libc.so.6 =>' in s),None),'version':cmd([*runt,p,'--version'])[0],'file_sha256':sha(p.read_bytes()),'file':profile(p)}
 lib=root/'lib';lib.mkdir(exist_ok=True);p=lib/'libc.so.6';p.unlink(missing_ok=True);p.symlink_to(target_lib)
 original=root/'original';shutil.copy2(src,original)
 out=root/'gzip';v=cmd([ed,'--set-rpath',wanted,'--output',out,src])
 case={'edit_status':v[0],'diagnostic':v[2],'path_length':len(wanted),'path_components':len(wanted.split(':')),'original':run_case(original,lib)}
 if not v[0]:
  case['emitted']=run_case(out,lib);slim=root/'gzip.stripped'
  if arch=='amd64':be(['strip','-o',slim,out])
  else:subprocess.run(['/usr/bin/strip','-o',slim,out],check=True)
  case['stripped']=run_case(slim,lib)
  p.unlink();case['withdrawn']=run_case(slim,lib);p.symlink_to(target_lib)
 print(arch,tool,n,'actual',len(wanted),[(k, (a:=case[k])['file']['size'],a['status'],a['round_trip']) for k in ('original','emitted','stripped') if k in case],flush=True)
 return case
if __name__=='__main__':
 arch,tool,*lengths=sys.argv[1:]
 out=d/f'{arch}-{tool}.json';data=json.loads(out.read_text()) if out.exists() else {}
 for n in lengths:data[n]=measure(arch,tool,int(n));out.write_text(json.dumps(data,indent=2))
