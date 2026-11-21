from pathlib import Path
import sys,struct,subprocess,json,tempfile,hashlib
from indexed import image
d=Path(sys.argv[1]);out=[]
with tempfile.TemporaryDirectory() as tmp:
 p=Path(tmp)
 for kind in ['shared','separate']:
  source=(d/'new-inputs'/('free.elf.'+kind)).read_bytes();old=image(source)['linked'];start=old['rows'][0][0];pos=start
  while struct.unpack_from('<I',source,pos)[0]:pos+=8
  pos+=8;assert struct.unpack_from('<II',source,pos)==(1,205)
  for dormant in [205,152]:
   b=bytearray(source);struct.pack_into('<I',b,pos+4,dormant);s=p/'source';s.write_bytes(b)
   for force in [False,True]:
    o=p/'published';r=subprocess.run([d/'candidate',*(['--force-rpath'] if force else []),'--set-rpath','/nonexistent:$ORIGIN/libs','--output',o,s],capture_output=True)
    assert not r.returncode,r.stderr;bs=o.read_bytes();roles=image(bs);pool=roles['linked']['poolFile'];rspan=bs[pool+205:pool+218]
    assert rspan==(bytes(13) if kind=='separate' and dormant==152 else b'/nonexistent\0')
    out.append(dict(audit=kind,source=hashlib.sha256(b).hexdigest(),dormantIndex=dormant,dormantValueByte=pos+4,force=force,target=hashlib.sha256(bs).hexdigest(),oldAtCopiedIndex=rspan.hex(),role=roles['linked']))
(d/'residual.json').write_text(json.dumps(out,indent=2)+'\n')
