from pathlib import Path
import sys,struct,subprocess,json,hashlib,os
src,native,lean,old,new,out=map(Path,sys.argv[1:7]);out.mkdir(exist_ok=True)
b=src.read_bytes(); ph=struct.unpack_from('<Q',b,32)[0]; size,count=struct.unpack_from('<HH',b,54)
q=next(i for i in range(ph,ph+size*count,size) if struct.unpack_from('<I',b,i)[0]==2)
off,addr,_,width=struct.unpack_from('<4Q',b,q+8)
stop=next(i for i in range(width//16) if struct.unpack_from('<Q',b,off+i*16)[0]==0)
assert stop+2<width//16
def w(x,value): return (x,struct.pack('<Q',value))
res={};files=[]
for case,changes in {'original':[],'after-null':[w(off+16*(stop+1),29),w(off+16*(stop+1)+8,2**63)],'partial-after-stop':[w(q+32,width-1)],'missing-stop':[w(q+32,16*stop)],'outside':[w(q+32,len(b)*2)]}.items():
 data=bytearray(b)
 for pos,buf in changes:data[pos:pos+len(buf)]=buf
 path=out/case;path.write_bytes(data);files.append(path)
 p=subprocess.run([native,'--print-rpath',path],capture_output=True)
 res[case]={'sha256':hashlib.sha256(data).hexdigest(),'cli':[p.returncode,p.stdout.hex(),p.stderr.decode()]}
for key,lib in [('old',old),('candidate',new)]:
 p=subprocess.run([lean,'-DwarningAsError=true','--run',Path(__file__).with_name('Compare.lean'),*files],env=dict(os.environ,LEAN_PATH=str(lib)),capture_output=True,text=True,check=True)
 for path,line in zip(files,p.stdout.splitlines(),strict=True):res[path.name][key]=line.removeprefix(str(path)+' ')
assert all(r['old']==r['candidate'] for r in res.values())
(out/'results.json').write_text(json.dumps(res,indent=2)+'\n')
