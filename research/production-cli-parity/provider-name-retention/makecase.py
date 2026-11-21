from pathlib import Path
import struct
def split(d):
 c=d/'cases';s=bytearray((c/'6ffffefc.linked').read_bytes())
 struct.pack_into('<II',s,0x6fdc,0x6ffffefa,31)
 for n in ['split-index','split-stored']:
  if n=='split-stored':s[20480+41:20480+48]=b'foo.so\0'
  (c/n).write_bytes(s)
def extra(d):
 split(d)
 c=d/'cases';raw=(c/'6ffffefc.linked').read_bytes()
 for n,at,z in [('no-mapped',52+7*32,b'\0'*4),('distinct-paths',20480+21,b'$ORIGIN/b\0')]:
  b=bytearray(raw);b[at:at+len(z)]=z;(c/n).write_bytes(b)
def manifest(d,t):
 rows=[]
 for line in (d/'old.tsv').read_text().splitlines()[:43]:
  xs=line.split('\t');xs[-2]=str(d/(t+'-outs')/xs[0]);rows.append(xs)
 for x in ['split-index','split-stored','no-mapped','distinct-paths']:
  for form in ['solo','set']:
   k=x+'-'+form;extra=['--set-rpath','$ORIGIN/a'] if form=='set' else []
   rows.append([k,*extra,'--replace-needed','libchoice.so','foo.so','--output',str(d/(t+'-outs')/k),str(d/'cases'/x)])
 out=d/(t+'-outs');out.mkdir(exist_ok=True)
 for xs in rows:
  p=Path(xs[-2]);p.write_bytes(b'SENTINEL');p.chmod(0o640)
 (d/(t+'.tsv')).write_text(''.join('\t'.join(x)+'\n' for x in rows))
