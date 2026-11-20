"""Synthetic duplicate flags on a real DSO; no portable-ABI-validity claim."""
import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
def tables(data):
 wide=data[4]==2;end='<' if data[5]==1 else '>';word='Q' if wide else 'I';ws=8 if wide else 4
 read=lambda fmt,pos:struct.unpack_from(end+fmt,data,pos)
 ph,sh=read(word*2,32 if wide else 28);ps,pn,ss,sn=read('HHHH',54 if wide else 42)
 sections=[read('IIQQQQIIQQ' if wide else 'IIIIIIIIII',sh+i*ss) for i in range(sn)]
 programs=[read('IIQQQQQQ' if wide else 'IIIIIIII',ph+i*ps) for i in range(pn)]
 dy,=[r for r in sections if r[1]==6]
 pd,=[r for r in programs if r[0]==2];runtime=(pd[2],pd[5]) if wide else (pd[1],pd[4])
 def rows(pos,n):
  out=[]
  for base in range(pos,pos+n,2*ws):
   tag,value=read(word*2,base)
   if tag==0:return out,base
   out.append((tag,value,base+ws))
  raise ValueError('unterminated DYNAMIC')
 return end,word,ws,rows(dy[4],dy[5]),rows(*runtime),dy

def main():
 p=argparse.ArgumentParser()
 for key in ('library','candidate','assembler','linker','qemu','loader','glibc','tool-libs','assembly','work'):
  p.add_argument('--'+key,required=True,type=Path)
 a=p.parse_args()
 for key,value in vars(a).items():setattr(a,key,value.resolve())
 a.work.mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 src=a.library.read_bytes();end,word,ws,linked,direct,dy=tables(src)
 assert linked==direct and not any(k==0x6ffffffb for k,v,p in linked[0])
 firstnull=linked[1];assert firstnull+4*2*ws<=dy[4]+dy[5]
 env=dict(os.environ,LD_LIBRARY_PATH=str(a.tool_libs))
 guestenv={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT')}
 root=a.work/'root';(root/'lib/s390x-linux-gnu').mkdir(parents=True);os.symlink(a.glibc/'libc.so.6',root/'lib/s390x-linux-gnu/libc.so.6')
 obj=a.work/'client.o';client=a.work/'client'
 subprocess.run([a.assembler,'-o',obj,a.assembly],env=env,check=True,capture_output=True)
 subprocess.run([a.linker,'-dynamic-linker','/lib/ld64.so.1','--no-as-needed','--allow-shlib-undefined','-o',client,obj,a.library],env=env,check=True,capture_output=True)
 def call(directory):
  r=subprocess.run([a.qemu,'-L',root,a.loader,'--inhibit-cache','--library-path',directory,client],env=guestenv,capture_output=True)
  return {'status':r.returncode,'stderr_hex':r.stderr.hex()}
 records=[]
 for label,values in [('absent',[]),('single',[0]),('single-already',[0x800]),('triple',[0,0,0])]:
  source=bytearray(src)
  for i,value in enumerate(values):struct.pack_into(end+word*2,source,firstnull+i*2*ws,0x6ffffffb,value)
  before=a.work/(label+'-source.so');before.write_bytes(source)
  directory=a.work/(label+'-actual');directory.mkdir();out=directory/'libz.so.1'
  r=subprocess.run([a.candidate,'--no-default-lib','--output',out,before],capture_output=True)
  assert r.returncode==0,(label,r.stderr)
  _,_,_,shrows,phrows,_=tables(out.read_bytes());expected=[0x800] if not values else [v|0x800 if i in (0,len(values)-1) else v for i,v in enumerate(values)]
  for rs,_ in (shrows,phrows):assert [v for k,v,pos in rs if k==0x6ffffffb]==expected
  actual=call(directory);assert actual['status']!=0 and b'libc.so.6' in bytes.fromhex(actual['stderr_hex'])
  if label=='single-already':assert out.read_bytes()==source
  row={'label':label,'source_sha256':sha(before),'output_sha256':sha(out),'expected_values':expected,'call':actual}
  if label=='triple':
   middle=firstnull+3*ws
   assert out.read_bytes()[middle:middle+ws]==source[middle:middle+ws]
   row['middle_literal_retained']=True
   variants=[]
   for name,vs in [('unchanged',[0,0,0]),('first-only',[0x800,0,0]),('first-last',[0x800,0,0x800]),('all',[0x800,0x800,0x800])]:
    d=a.work/('triple-'+name);d.mkdir();b=bytearray(source)
    for i,v in enumerate(vs):struct.pack_into(end+word,b,firstnull+i*2*ws+ws,v)
    (d/'libz.so.1').write_bytes(b);result=call(d)
    assert result['status']==(0 if name in ('unchanged','first-only') else 127)
    variants.append({'label':name,'values':vs,'middle_literal_retained':b[middle:middle+ws]==source[middle:middle+ws],'call':result})
   row['variants']=variants
  records.append(row)
 # A NOTE slot becomes an independently retained one-byte opaque program role.
 # This is an explicit synthetic source alteration, not an ABI-validity assertion.
 assert ws==8
 ph=struct.unpack_from(end+'Q',src,32)[0];ps,pn=struct.unpack_from(end+'HH',src,54)
 note,=[i for i in range(pn) if struct.unpack_from(end+'I',src,ph+i*ps)[0]==4]
 for label,delta,length,already in [('equal-first',0,1,False),('conflict-first',6,1,False),
     ('middle',16,1,False),('middle-byte',22,1,False),('equal-last',32,1,False),('conflict-last',38,1,False),
     ('far',len(src)+99,1,False),('identity-wide',6,2*len(src),True)]:
  source=bytearray(src)
  for i in range(3):struct.pack_into(end+word*2,source,firstnull+i*2*ws,0x6ffffffb,0x800 if already and i in (0,2) else 0)
  offset=delta if label=='far' else firstnull+ws+delta
  address=dy[3]+offset-dy[4]
  struct.pack_into(end+'IIQQQQQQ',source,ph+note*ps,0x600000fb,4,offset,address,address,length,length,1)
  before=a.work/(label+'-source.so');before.write_bytes(source)
  out=a.work/(label+'-actual.so');out.write_bytes(b'SENTINEL')
  proc=subprocess.run([a.candidate,'--no-default-lib','--output',out,before],capture_output=True)
  positive=not label.startswith('conflict')
  assert (proc.returncode==0)==positive,(label,proc.stderr)
  if positive:
   assert out.read_bytes()[offset:min(offset+length,len(source))]==source[offset:min(offset+length,len(source))]
   assert out.read_bytes()[ph:ph+pn*ps]==source[ph:ph+pn*ps]
   if already:assert out.read_bytes()==source
  else:assert out.read_bytes()==b'SENTINEL'
  assert before.read_bytes()==source
  records.append({'label':label,'source_sha256':sha(before),'output_sha256':sha(out),'status':proc.returncode,
                  'stderr_hex':proc.stderr.hex(),'opaque_offset':offset,'opaque_length':length,'expected_success':positive})
 assert a.library.read_bytes()==src
 (a.work/'results.json').write_text(json.dumps({'inputs':{k:sha(getattr(a,k)) for k in ('library','candidate','qemu','loader','assembly')},'cases':records,'domain':'synthetic repeated active DT_FLAGS_1 on compiler-produced real s390x zlib; no ABI-valid duplicate claim'},indent=2)+'\n')
 print(json.dumps({'actual_operations':len(records),'triple_alternatives':4}))

if __name__=="__main__":main()
