from pathlib import Path
import json,gzip,subprocess as sp,re
def recover(root,hist,d,g):
 old=hist.parent/'original-load-reads';sched=hist.parent/'scheduled-emission';edits=json.loads((old/'lower-edits.json').read_text());gg=json.load(gzip.open(old/'structural-bindings.json.gz'))
 git=lambda *xs:sp.check_output(['git','-C',root,*xs])
 kdir=d/'ancestry';kdir.mkdir(exist_ok=True)
 targets=re.findall(r'^--- a/(\w+).lean$',(sched/'qualification.patch').read_text(),re.M)
 for n in set(targets)|{'FixedFile','NoteMemoryView'}:
  if n in edits:
   e=edits[n]; lines=git('cat-file','blob',e['base']).splitlines(keepends=True)
   data=b''.join(b''.join(lines[z[0]:z[1]]) if isinstance(z,list) else z.encode() for z in e['edits'])
  elif (old/(n+'.lean')).exists():data=(old/(n+'.lean')).read_bytes()
  else:data=git('cat-file','blob',gg[n]['blob'])
  (kdir/(n+'.lean')).write_bytes(data)
 for t,x in [(0,old/'structural.patch'),(1,sched/'qualification.patch')]:sp.run(['patch','-s',f'-p{t}','-i',x],cwd=kdir,check=True)
 src=git('show','027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6:lean/Patchelf/Elf/ByteRoundtrip.lean').decode()
 (kdir/'RowsCongruent.lean').write_text("import Patchelf.Elf.Parser\nnamespace Patchelf.Elf\nopen Layout\n"+src[src.index("theorem decodeDynamicLoop_congr"):src.index("/-! ## .dynamic section discharge",src.index("theorem decodeDynamicLoop_congr"))]+"end Patchelf.Elf\n")
 (kdir/'DecodedFrame.lean').write_bytes(git('show','63d4bc04c77dbd740b425044ab1554aad0472910:research/production-cli-parity/path-insertion/validation/DecodedFrame.lean').replace(b'Patchelf.Elf.ByteRoundtrip',b'RowsCongruent'))
 return kdir
