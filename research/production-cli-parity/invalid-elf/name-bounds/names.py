"""Exercise sh_name byte offsets and absent-name distinctions independently of the writer."""
import argparse,hashlib,json,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('tests','candidate','previous','cpp','out'):p.add_argument('--'+key,required=True,type=Path)
a=p.parse_args();sha=lambda x:hashlib.sha256(x).hexdigest();report={}
with tempfile.TemporaryDirectory(prefix='sh-name-') as td:
  work=Path(td)
  for file in ('no-rpath-prebuild/no-rpath-amd64','endianness/ppc64/main','no-rpath-prebuild/no-rpath-i386','no-rpath-prebuild/no-rpath-powerpc'):
    original=(a.tests/file).read_bytes()
    for case in ('normal','table-empty-used','offset-equals-size','last-nul','middle-of-name','no-names','empty-unused','undefined-unused','sectionless'):
      data=bytearray(original); w=8 if data[4]==2 else 4;e='little' if data[5]==1 else 'big'
      def rd(i,n): return int.from_bytes(data[i:i+n],e)
      def wr(i,n,v): data[i:i+n]=v.to_bytes(n,e)
      ph=40 if w==8 else 32;sh=rd(ph,w)
      ent=58 if w==8 else 46;step=rd(ent,2);count=rd(ent+2,2);idx=rd(ent+4,2)
      nsect=sh+idx*step;bound_field=nsect+(32 if w==8 else 20)
      size=rd(bound_field,w);first=sh+step
      if case in ('no-names','empty-unused','undefined-unused'):
        for j in range(count):wr(sh+j*step,4,0)
      if case in ('table-empty-used','empty-unused'): wr(bound_field,w,0)
      if case=='undefined-unused':wr(ent+4,2,0)
      if case=='offset-equals-size':wr(first,4,size)
      if case=='last-nul':wr(first,4,size-1)
      if case=='middle-of-name':wr(first,4,rd(first,4)+1)
      if case=='sectionless':
        wr(ph,w,0);wr(ent+2,2,0);wr(ent+4,2,0)
      src=work/'in';dst=work/'out';src.write_bytes(data)
      row={'source':sha(data)}
      for n in ('candidate','previous','cpp'):
        dst.write_bytes(b'sentinel')
        r=subprocess.run([getattr(a,n),'--output',dst,src],capture_output=True,timeout=12)
        out=dst.read_bytes();row[n]={'exit':r.returncode,'stderr':r.stderr.decode(errors='replace').strip(),'identity':out==data,'sentinel':out==b'sentinel'}
        assert src.read_bytes()==data
        assert (not r.returncode and out==data) or (r.returncode>0 and out==b'sentinel')
      report[file+'/'+case]=row
a.out.write_text(json.dumps(report,indent=2)+'\n')
