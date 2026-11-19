#!/usr/bin/env python3
"""Native interpreter resolution on the fixed pristine bluetooth-sendto and certified copy; no GUI startup."""
import argparse,hashlib,json,pathlib,re,struct,subprocess
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--package',required=True,type=pathlib.Path);p.add_argument('--after',type=pathlib.Path);p.add_argument('--out',required=True,type=pathlib.Path);a=p.parse_args();d=a.package.resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();before=d/'bin/before';assert sha(before)=='3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124';soname='libgnome-bluetooth-3.0.so.13';private=d/'lib'/soname;assert sha(private)=='2555a1a335cb6d3bac6b0c71ed444958171f4c080e4cef784f326ea90c51f7f6'
b=before.read_bytes();ph=struct.unpack_from('<Q',b,32)[0];st,n=struct.unpack_from('<HH',b,54);ps=[struct.unpack_from('<IIQQQQQQ',b,ph+i*st)for i in range(n)];ips=[r for r in ps if r[0]==3];assert len(ips)==1;ip=ips[0];interp=pathlib.Path(b[ip[2]:ip[2]+ip[5]].rstrip(bytes(1)).decode());assert interp.is_absolute();env={'PATH':'/usr/bin:/bin','LANG':'C','LC_ALL':'C','HOME':str(d/'home'),'XDG_CACHE_HOME':str(d/'cache'),'XDG_CONFIG_HOME':str(d/'config')};cases=[('pristine',before)]
if a.after:
 target=a.after.resolve();expected=bytearray(b);dyn=[r for r in ps if r[0]==2];assert len(dyn)==1;r=dyn[0]
 for off in range(r[2],r[2]+r[5],16):
  if struct.unpack_from('<Q',b,off)[0]==0:break
 expected[off:off+16]=struct.pack('<QQ',29,2646);assert target.read_bytes()==expected,'Expected certified zero-copy writer changes only terminal DYNAMIC row'
 cases.append(('certified-after',target))
result={'interpreter':str(interp),'interpreter_sha256':sha(interp),'request':'runpath $ORIGIN/../lib','environment':env,'private_library_sha256':sha(private),'private_library_stat':{'device':private.stat().st_dev,'inode':private.stat().st_ino},'cases':[],'scope':'Native PT_INTERP --list package lookup; not successful GUI startup, native program functional proof, or whole loader equivalence.'}
for label,f in cases:
 h=sha(f);cmd=[str(interp),'--list',str(f)];r=subprocess.run(cmd,env=env,cwd=d,capture_output=True,text=True,timeout=15);assert r.returncode==0 and not r.stderr
 line=[l for l in r.stdout.splitlines()if re.match(r'\s*'+re.escape(soname)+r'\s+=>',l)];assert len(line)==1;path=pathlib.Path(line[0].split('=>',1)[1].strip().split(' (0x',1)[0]);resolved=path.resolve();stat=resolved.stat();record={'role':label,'command':cmd,'file_sha256':h,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'selected_path':str(path),'resolved_path':str(resolved),'selected_sha256':sha(resolved),'selected_stat':{'device':stat.st_dev,'inode':stat.st_ino},'private_selected':resolved==private.resolve()};assert record['selected_sha256']==sha(private);assert record['private_selected']==(label=='certified-after');assert sha(f)==h
 if label=='certified-after':assert record['selected_stat']==result['private_library_stat']
 result['cases'].append(record)
with a.out.open('x')as out:json.dump(result,out,indent=2);out.write('\n')
print(a.out)
