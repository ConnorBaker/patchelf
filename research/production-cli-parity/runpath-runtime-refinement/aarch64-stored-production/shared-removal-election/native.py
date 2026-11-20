import subprocess, hashlib, pathlib, json
import argparse
parser=argparse.ArgumentParser()
for name in ("old","new","apt","leading","partial","output"):
 parser.add_argument("--"+name,type=pathlib.Path,required=True)
a=parser.parse_args();p=a.output.resolve();p.mkdir(exist_ok=False,parents=True)
bins=[a.old.resolve(),a.new.resolve()]
base=a.apt.resolve()
cases={'absent':base/'source','trailing':base/'candidate-set','leading':a.leading.resolve()}
data=bytearray((base/'candidate-set').read_bytes())
import struct
ph,=struct.unpack_from('<Q',data,32); nc,=struct.unpack_from('<H',data,56)
off=next(struct.unpack_from('<Q',data,ph+56*i+8)[0] for i in range(nc) if struct.unpack_from('<I',data,ph+56*i)[0]==2)
j=0
while struct.unpack_from('<Q',data,off+16*j)[0] not in {0,15,29}: j+=1
assert struct.unpack_from('<Q',data,off+16*j)[0] in {15,29}
last=off+16*j; data[off:last+16]=data[last:last+16]+data[off:last]
(p/'interleaved').write_bytes(data); cases['interleaved']=p/'interleaved'
orig=(base/'source').read_bytes()
pht=next(ph+56*i for i in range(nc) if struct.unpack_from('<I',orig,ph+56*i)[0]==0x6474e550)
dp=next(ph+56*i for i in range(nc) if struct.unpack_from('<I',orig,ph+56*i)[0]==2)
va=struct.unpack_from('<Q',orig,dp+16)[0];slot=last
for old,residual,width in [(0,37,8),(1508,37,24),(1508,1508,24)]:
 k=f'{old}-{residual}-{width}'; bs=bytearray(orig); start=slot+32-width
 struct.pack_into('<IIQQQQQQ',bs,pht,0x6ffea000,4,start,va+start-off,va+start-off,width,width,1)
 struct.pack_into('<Q',bs,slot+8,old);struct.pack_into('<Q',bs,slot+24,residual)
 source=p/(k+'.src'); source.write_bytes(bs); mid=p/(k+'.middle')
 subprocess.run([bins[0],'--set-rpath','libc.so.6','--output',mid,source],check=True)
 cases[k]=mid
cases['partial']=a.partial.resolve()
records=[]
for k,s in cases.items():
 assert s.is_file(),s
 row={'case':k,'source':hashlib.sha256(s.read_bytes()).hexdigest(),'runs':[]}
 for i,b in enumerate(bins):
  out=p/f'{k}-{i}.out'; out.write_bytes(b'unchanged sentinel')
  cmd=[str(b),'--remove-rpath','--output',str(out),str(s)]
  execution=subprocess.run(cmd,capture_output=True)
  assert execution.returncode==(1 if k=='partial' else 0)
  if execution.returncode: assert out.read_bytes()==b'unchanged sentinel'
  expected=out.read_bytes()
  traced=p/f'{k}-{i}.traced'; traced.write_bytes(b'unchanged sentinel')
  cmd[3]=str(traced)
  proc=subprocess.run(['gdb','-nx','-batch','-x',str(pathlib.Path(__file__).with_name('count.gdb')),'--args',*cmd],capture_output=True,text=True)
  (p/f'{k}-{i}.log').write_text(proc.stdout+proc.stderr)
  assert traced.read_bytes()==expected and proc.returncode==0
  count=next(x for x in proc.stdout.splitlines() if x.startswith('reader='))
  row['runs'].append(dict(count=count,out=hashlib.sha256(expected).hexdigest(),status=execution.returncode,
                          stderr=execution.stderr.decode(),stdout=execution.stdout.decode()))
 assert row['runs'][0]['count']=='reader='+str({'absent':1,'leading':3,'interleaved':3}.get(k,2))
 assert row['runs'][1]['count']=='reader=1'
 assert all(row['runs'][0][f]==row['runs'][1][f] for f in ('out','status','stdout','stderr'))
 records.append(row)
(p/'native.json').write_text(json.dumps(records,indent=2)+'\n')
