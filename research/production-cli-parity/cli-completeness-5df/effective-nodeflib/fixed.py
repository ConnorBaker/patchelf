"""Native typed and ARM fixed-layout NODEFLIB occurrence controls."""
import argparse,hashlib,json,struct,subprocess
from pathlib import Path
from duplicates import tables
p=argparse.ArgumentParser()
for key in ('native','arm','candidate','work'):p.add_argument('--'+key,required=True,type=Path)
a=p.parse_args();a.work.mkdir();sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();records=[]
for arch in ('native','arm'):
 original=getattr(a,arch);source=original.read_bytes();end,word,ws,linked,direct,dy=tables(source)
 assert linked==direct and not any(k==0x6ffffffb for k,v,p in linked[0])
 firstnull=linked[1];assert firstnull+4*2*ws<=dy[4]+dy[5]
 for label,values in [('absent',[]),('single',[0]),('already',[0x800]),('triple',[0,0,0])]:
  before=bytearray(source)
  for i,v in enumerate(values):struct.pack_into(end+word*2,before,firstnull+i*2*ws,0x6ffffffb,v)
  src=a.work/(arch+'-'+label+'-source.so');src.write_bytes(before);out=a.work/(arch+'-'+label+'.so')
  proc=subprocess.run([a.candidate,'--no-default-lib','--output',out,src],capture_output=True)
  assert proc.returncode==0,(arch,label,proc.stderr)
  _,_,_,shrows,phrows,_=tables(out.read_bytes())
  expected=[0x800] if not values else [v|0x800 if i in (0,len(values)-1) else v for i,v in enumerate(values)]
  for rs,_ in (shrows,phrows):assert [v for k,v,pos in rs if k==0x6ffffffb]==expected
  if label=='already':assert out.read_bytes()==before
  assert src.read_bytes()==before and original.read_bytes()==source
  records.append({'arch':arch,'label':label,'expected':expected,'source_sha256':sha(src),'output_sha256':sha(out)})
(a.work/'results.json').write_text(json.dumps({'candidate_sha256':sha(a.candidate),'cases':records},indent=2)+'\n');print(json.dumps({'cases':len(records)}))
