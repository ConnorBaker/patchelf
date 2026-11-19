#!/usr/bin/env python3
"""Copy-only comparison of pinned upstream removal with existing standalone bytes; no ELF execution."""
import argparse,hashlib,json,pathlib,shutil,struct,subprocess
p=argparse.ArgumentParser(description=__doc__)
for n in ['source','standalone','upstream','out']:p.add_argument('--'+n,required=True,type=pathlib.Path)
a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=False);a.source=a.source.resolve();a.standalone=a.standalone.resolve();a.upstream=a.upstream.resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert sha(a.upstream)=='9818bc61734123938ed3fdde397a7ee0cb2d453c8037a241717e67a88e02d4cd'
def inspect(b):
 ph=struct.unpack_from('<Q',b,32)[0];stride,count=struct.unpack_from('<HH',b,54);ps=[struct.unpack_from('<IIQQQQQQ',b,ph+i*stride)for i in range(count)];ds=[r for r in ps if r[0]==2];assert len(ds)==1;d=ds[0];rows=[]
 for off in range(d[2],d[2]+d[5],16):
  tag,value=struct.unpack_from('<QQ',b,off);rows.append({'at':off,'tag':tag,'value':value})
  if tag==0:break
 def value(t):
  vs=[r['value']for r in rows if r['tag']==t];assert len(vs)==1;return vs[0]
 va=value(5);size=value(10);maps=[r[2]+va-r[3]for r in ps if r[0]==1 and r[3]<=va and va+size<=r[3]+r[5]];assert len(maps)==1;pool=maps[0]
 paths=[]
 for r in rows:
  if r['tag']in(15,29):
   at=pool+r['value'];end=b.index(0,at,pool+size);paths.append({'tag':r['tag'],'row_at':r['at'],'text_at':at,'text':b[at:end].decode()})
 return {'dynamic_rows_through_NULL':rows,'paths':paths}
original=a.source.read_bytes();standalone=a.standalone.read_bytes();prior=sha(a.source);old=inspect(original);assert len(old['paths'])==1;path=old['paths'][0];target=a.out/'upstream-removed';shutil.copyfile(a.source,target);cmd=[str(a.upstream),'--remove-rpath',str(target)];r=subprocess.run(cmd,capture_output=True,text=True,timeout=15);assert r.returncode==0
upstream=target.read_bytes();needle=path['text'].encode()+bytes(1)
def view(b):return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'observed':inspect(b),'old_path_NUL_occurrences':[i for i in range(len(b))if b.startswith(needle,i)],'old_row_16bytes_hex':b[path['row_at']:path['row_at']+16].hex()}
def diffs(left,right):
 points=[i for i in range(min(len(left),len(right)))if left[i]!=right[i]];groups=[]
 for i in points:
  if groups and groups[-1][1]==i:groups[-1][1]=i+1
  else:groups.append([i,i+1])
 return {'different_byte_count':len(points),'different_half_open_ranges':groups,'lengths':[len(left),len(right)]}
report={'command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'upstream_tool_sha256':sha(a.upstream),'source':view(original),'standalone':view(standalone),'upstream':view(upstream),'source_vs_standalone':diffs(original,standalone),'source_vs_upstream':diffs(original,upstream),'standalone_vs_upstream':diffs(standalone,upstream),'scope':'No native ELF execution; original and standalone are read-only; copy-only upstream removal.'};assert sha(a.source)==prior and a.standalone.read_bytes()==standalone;assert not report['upstream']['observed']['paths'];(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(a.out/'report.json')
