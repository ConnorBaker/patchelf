import argparse, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser(); p.add_argument('--binary',type=Path,required=True);p.add_argument('--sources',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
a=p.parse_args(); binary=a.binary.resolve(); sources=a.sources.resolve(); out=a.out.resolve();out.mkdir()
text=b'GLIBCXX_3.4.32'; sha=lambda b:hashlib.sha256(b).hexdigest()
def run(cmd):
 r=subprocess.run(cmd,capture_output=True,timeout=40)
 return {'rc':r.returncode,'stdout_hex':r.stdout.hex(),'stderr_hex':r.stderr.hex()}
rows={}
for name in ('decoy1518','decoy1519','decoy1540','decoy1541','point65007','point65008','extent1554','extent1555','both-equal','different-old','live-initial-nonzero','unmodified-apt'):
 d=out/name;d.mkdir(); src=sources/name/'in'; old=src.read_bytes()
 m=d/'published set';o=d/'published remove';z=d/'repeat set'; sent=b'destination sentinel\x00'; m.write_bytes(sent)
 row={'source_sha256':sha(old),'original_print':run([binary,'--print-rpath',src])}
 row['set']=run([binary,'--set-rpath',text,'--output',m,src])
 if not row['set']['rc']:
  row['middle_sha256']=sha(m.read_bytes());row['middle_print']=run([binary,'--print-rpath',m])
  o.write_bytes(sent); row['remove']=run([binary,'--remove-rpath','--output',o,m]); row['output_sha256']=sha(o.read_bytes())
  if not row['remove']['rc']:row['removed_print']=run([binary,'--print-rpath',o]);row['restored']=o.read_bytes()==old
  row['repeat_set']=run([binary,'--set-rpath',text,'--output',z,m]);row['repeat_identity']=z.exists() and z.read_bytes()==m.read_bytes()
 else: assert m.read_bytes()==sent
 expected=name not in {'point65007','extent1554','different-old','live-initial-nonzero'}
 assert (row['set']['rc']==0)==expected,(name,row)
 if expected:
  assert row['middle_print']['stdout_hex']==(text+b'\n').hex() and row['middle_print']['rc']==0
  assert row['remove']['rc']==0 and row['restored'] and row['removed_print']['stdout_hex']=='0a'
  assert row['repeat_identity']
 assert src.read_bytes()==old
 rows[name]=row
(out/'report.json').write_text(json.dumps({'binary_sha256':sha(binary.read_bytes()),'text_hex':text.hex(),'cases':rows},indent=2)+'\n')
