"""Execute the 35 original commands on a specified, source-bound compiled Main tier."""
from pathlib import Path
import os,sys,subprocess as sp,shutil,tempfile
rev,out=sys.argv[1:3];repo=Path(sys.argv[3]).resolve();out=Path(out).resolve()
with tempfile.TemporaryDirectory() as tmp:
 t=Path(tmp);p=t/'contexts';p.mkdir()
 base='research/denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/operation-retention/contexts-c623/'
 for n in ['replay.py','orig160.gz','orig176.gz','long-directory-name.gz']:
  (p/n).write_bytes(sp.check_output(['git','-C',repo,'show','c709f380f:'+base+n]))
 f=p/'replay.py';s=f.read_text().replace('c623bb2f50e5ba82911df922b152750afa3a4fb1',rev).replace("assert got==json.loads(gzip.decompress((p/'observations.json.gz').read_bytes()))","(p.parent/'measured.json').write_text(json.dumps(got))");f.write_text(s)
 sp.run([sys.executable,'-B',f],check=True)
 shutil.copy(t/'measured.json',out)
