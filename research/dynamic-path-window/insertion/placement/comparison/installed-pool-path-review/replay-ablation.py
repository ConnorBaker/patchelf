import pathlib,struct,json,subprocess,os,hashlib,importlib.util
import argparse,tempfile
p=argparse.ArgumentParser()
for key in ['lake','mathlib','imports','source','old-cli','new-cli','remove-cli','out']:
 p.add_argument('--'+key,type=pathlib.Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
w=pathlib.Path(tempfile.mkdtemp(prefix='pool-ablation-',dir=a.out.resolve()))
def sha(raw):return hashlib.sha256(raw).hexdigest()
def elf_fields(blob):
 u=lambda f,o:struct.unpack_from('<'+f,blob,o)[0]
 assert blob[:6]==b'\x7fELF\x02\x01'
 ps=[u('Q',32)+j*u('H',54) for j in range(u('H',56))]
 d,=[q for q in ps if u('I',q)==2];off=u('Q',d+8);rows=[]
 for j in range(u('Q',d+32)//16):
  tag,v=struct.unpack_from('<QQ',blob,off+16*j)
  if tag==0:break
  rows.append((tag,v))
 else:raise ValueError('missing terminator')
 ss=[u('Q',40)+j*u('H',58) for j in range(u('H',60))]
 ds,=[q for q in ss if u('I',q+4)==6];pool=ss[u('I',ds+40)]
 return off,u('Q',d+16),rows,ds,u('Q',pool+24),u('Q',pool+32)
source_hash=sha(a.source.read_bytes());original=a.source.read_bytes(); assert sha(original)=='3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124'
start,va,rows,sh,pool,length=elf_fields(original);slot=start+16*len(rows)
raw=bytearray(original);raw[pool+2646:pool+2646+10]=b'/lib\0/lib\0';struct.pack_into('<Q',raw,slot+8,2651)
src=w/'duplicate-residual.input';src.write_bytes(raw)
env=dict(os.environ,LEAN_PATH=str(a.imports.resolve()))
for k in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH']:env.pop(k,None)
report=[]
def run(label,module,path,args,error=None):
 out=w/(label+'.elf'); assert out.resolve()!=path.resolve()
 cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run',str(module),str(path),str(out)]+args
 p=subprocess.run(cmd,cwd=a.mathlib.resolve(),env=env,capture_output=True,text=True)
 record={'case':label,'command':cmd,'source':sha(path.read_bytes()),'exit':p.returncode,'stdout':p.stdout,'stderr':p.stderr}
 if error: assert p.returncode and (p.stdout+p.stderr).strip()=='uncaught exception: '+error and not out.exists()
 else: assert p.returncode==0 and out.exists();record.update(target=sha(out.read_bytes()),selected_index=struct.unpack_from('<Q',out.read_bytes(),slot+8)[0])
 report.append(record);return out
old=run('old-residual',a.old_cli.resolve(),src,['runpath','/lib'])
new=run('new-first-match',a.new_cli.resolve(),src,['runpath','/lib'])
assert struct.unpack_from('<Q',old.read_bytes(),slot+8)[0]==2651
assert struct.unpack_from('<Q',new.read_bytes(),slot+8)[0]==2646
for label,p in [('old',old),('new',new)]:
 out=run(label+'-undo',a.remove_cli.resolve(),p,[])
 report[-1]['exact_source_restored']=out.read_bytes()==raw
 assert report[-1]['exact_source_restored']==(label=='old')
alias=bytearray(raw); got=next(i for i,(tag,_) in enumerate(rows) if tag==3);struct.pack_into('<Q',alias,start+got*16+8,va+16*len(rows)+8)
alias_path=w/'value-alias.input';alias_path.write_bytes(alias)
run('old-eight-byte-domain',a.old_cli.resolve(),alias_path,['runpath','/lib'])
run('new-sixteen-byte-domain',a.new_cli.resolve(),alias_path,['runpath','/lib'],'candidate row overlaps an elected source observation')
(w/'ablation.json').write_text(json.dumps({'geometry':{'dynamic':start,'slot':slot,'pool':pool,'duplicate_indices':[2646,2651]},'cases':report},indent=2)+'\n')
assert sha(a.source.read_bytes())==source_hash
print(w/'ablation.json')
