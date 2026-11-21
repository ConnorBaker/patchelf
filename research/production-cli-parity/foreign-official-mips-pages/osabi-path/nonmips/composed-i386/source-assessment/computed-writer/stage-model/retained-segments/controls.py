from pathlib import Path
import json,os,re,struct,subprocess,sys,tempfile
repo,sdk=map(Path,sys.argv[1:3]); lib=sys.argv[3];src=subprocess.check_output(['git','-C',repo,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'])
def observer(kind,offset,size=1):
 b=bytearray(src);at=52+7*32
 # Use the last physical non-LOAD, preserving all genuine source LOAD/DYNAMIC entries.
 for i,x in [(0,kind),(1,offset),(2,0x8048000+offset),(3,0x8048000+offset),(4,size),(5,size),(6,4),(7,1)]:struct.pack_into('<I',b,at+4*i,x)
 return b
with tempfile.TemporaryDirectory() as t:
 w=Path(t); fixtures={'original':src,'staged':src[:7]+b'\x03'+src[8:]}
 for label,k in [('tls',7),('processor',0x70000000),('os',0x60000000),('stack',0x6474e551),('relro',0x6474e552)]:
  for pos in [32,33,2000]:fixtures[f'{label}-{pos}']=observer(k,pos)
 for name,bs in fixtures.items():(w/name).write_bytes(bs)
 if '--roles' in sys.argv[4:]:
  out=subprocess.check_output([sdk/'bin/lean','--run',Path(__file__).resolve().with_name('RoleCompare.lean'),*[name for name in fixtures if name.endswith('-33') or name in ('os-2000','original')]],cwd=w,env=dict(os.environ,LEAN_PATH=lib),text=True);print(out,end='')
  rows=out.splitlines();assert len(rows)==7
  for row in rows:
   name=row.split()[0]
   if name=='os-33':assert '(false, false, 33, 33, [15], [31])' in row
   elif name=='relro-33':assert '(true, true, 33, 33, [15], [31])' in row
   elif name.endswith('-33'):assert '(true, false, 33, 33, [15], [31])' in row
   elif name=='os-2000':assert '(true, true, 2000, 6096,' in row
  sys.exit()
 out=subprocess.check_output([sdk/'bin/lean','--run',Path(__file__).resolve().with_name('SegmentCases.lean'),*fixtures],cwd=w,env=dict(os.environ,LEAN_PATH=lib),text=True)
 rows=re.split(r'(?m)^(?=\S+ (?:15|29) Except\.)',out)[1:]
 for row in rows:
  print(' '.join(row.split()))
  name=row.split()[0]; conflict=name.endswith('-33') and not name.startswith('relro-')
  assert ('"retained segment source window differs",\n' in row or '"retained segment source window differs",' in row) == conflict,row
  assert row.count('"retained segment bytes differ"')==(2 if conflict else 0),row
  if not conflict:assert '"ok", "ok", "ok"' in ' '.join(row.split()),row
 assert len(rows)==34
