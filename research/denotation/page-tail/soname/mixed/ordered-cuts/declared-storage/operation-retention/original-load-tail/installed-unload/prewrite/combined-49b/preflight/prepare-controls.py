import gzip,hashlib,json,os,runpy,shutil,struct,subprocess as sp,sys
from pathlib import Path
s=Path(__file__).parent;r=Path('/home/connorbaker/Packages/patchelf-lean-rebased');h=r/'research/denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/normal-native-d11194a45';sel=r/'research/production-cli-parity/dual-path-provider/package-contract/all-runpaths/stored-index/shared-realization/fitting/ordinary/coverage/pool-source/index/selected';c=runpy.run_path(str(sel/'flag-publication/replay.py'));source=(Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7').read_bytes();assert hashlib.sha256(source).hexdigest()==c['SOURCE'];clean=c['zero_comment'](source);pl=sel/'moved-versions/after-clean/placement';plain=gzip.decompress((pl.parent/'one-import/plain.so.gz').read_bytes());moved=bytearray(plain);assert moved[3952]==24;moved[3952]=228;tight=bytearray(source);struct.pack_into('<QQ',tight,0xff480,0x6ffffff0,0xf0068);tight[999555]=0xa5
images={'choice-40.so':c['with_os'](clean,40,1),'choice-43.so':c['with_os'](clean,43,1),'choice-96.so':c['with_os'](clean,96,1),'blocked.so':c['with_os'](clean,40,57),'plain.so':plain,'moved4096.so':moved,'tight-original':tight,'original.so':source}
w=s/'publication';(w/'inputs').mkdir(parents=True,exist_ok=True)
for n,b in images.items():(w/'inputs'/n).write_bytes(b)
for n in ['controls.py','run-controls.py']:shutil.copy2(h/n,w/n)
os.link(s/'selected',w/'selected')
sp.run([sys.executable,w/'run-controls.py',s/'product/lean/.lake/build/bin/patchelf',h/'expected-3785.json'],check=True)
