import struct,subprocess,os,hashlib,json,argparse
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('source','editor','out'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();base=a.source.read_bytes();d=a.out.resolve();d.mkdir()
report={'editor':hashlib.sha256(a.editor.read_bytes()).hexdigest(),'original':hashlib.sha256(base).hexdigest()}
get=lambda data,fmt,pos:struct.unpack_from('<'+fmt,data,pos)
po,so=get(base,'QQ',32);ps,pn,ss,sn,ni=get(base,'HHHHH',54)
pr=next(i for i in range(po,po+pn*ps,ps) if get(base,'I',i)[0]==3)
off,w=get(base,'Q',pr+8)[0],get(base,'Q',pr+32)[0]
rows=[so+i*ss for i in range(sn)]
st=get(base,'Q',rows[ni]+24)[0]
names={base[st+get(base,'I',r)[0]:].split(b'\0')[0]:r for r in rows}
assert names[b'.gnu_debuglink'] and names[b'.rodata']
new=b'./'+b'a'*(w-4)+b'\xff';(d/'operand').write_bytes(new)
os.symlink(base[off:off+w-1],os.fsencode(d)+b'/'+new[2:])
for label in ('source','overlap'):
 b=bytearray(base)
 if label=='overlap':
  target=names[b'.gnu_debuglink']
  at=get(base,'Q',target+24)[0]
  # Keep the string name table intact. Move a nonallocated section to a known active one.
  struct.pack_into('<Q',b,target+24,get(b,'Q',names[b'.rodata']+24)[0])
 src=d/(label+'.elf');src.write_bytes(b);src.chmod(0o755)
 dest=d/(label+'.out');dest.write_bytes(b'sentinel');dest.chmod(0o755)
 def run(argv):
  r=subprocess.run(argv,cwd=d,capture_output=True,timeout=90);return(r.returncode,r.stderr.decode(errors='replace'))
 before=run([src]);edit=run([a.editor,'--set-interpreter',new,'--output',dest,src]);untouched=dest.read_bytes()==b'sentinel'
 after=None if edit[0] else run([dest]);assert src.read_bytes()==b and before[0]==0
 assert (edit[0]==0 and after[0]==0) if label=='source' else (untouched and 'output sections overlap' in edit[1])
 report[label]=dict(sha256=hashlib.sha256(b).hexdigest(),source=before,edit=edit,sentinel=untouched,target=after)
print(json.dumps(report,indent=2))
