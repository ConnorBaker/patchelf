"""Run both immutable natives through the existing source-event fixtures/harness; no compilation."""
import argparse,gzip,hashlib,json,os,runpy,shutil,struct,subprocess as sp,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=argparse.ArgumentParser(description=__doc__)
for name in ['native','selected','installed']:p.add_argument('--'+name,type=Path,required=True)
p.add_argument('--report',type=Path);a=p.parse_args()
frozen=json.loads((HERE/'receipt.json').read_text());assert sha(a.native)==frozen['nativeSHA'];assert sha(a.selected)==frozen['selectedNativeSHA']
# Share the exact selected source mutation functions and source/VM expected facts.
selected=next(x for x in HERE.parents if x.name=='selected')
controls=runpy.run_path(str(selected/'flag-publication/replay.py'))
source=a.installed.read_bytes();assert hashlib.sha256(source).hexdigest()==controls['SOURCE']
clean=controls['zero_comment'](source)
placement=selected/'moved-versions/after-clean/placement'
plain=gzip.decompress((placement.parent/'one-import/plain.so.gz').read_bytes());moved=bytearray(plain);assert moved[3952]==24;moved[3952]=228
tight=bytearray(source);struct.pack_into('<QQ',tight,0xff480,0x6ffffff0,0xf0068);tight[999555]=0xa5
images={'choice-40.so':controls['with_os'](clean,40,1),'choice-43.so':controls['with_os'](clean,43,1),'choice-96.so':controls['with_os'](clean,96,1),'blocked.so':controls['with_os'](clean,40,57),'plain.so':plain,'moved4096.so':moved,'tight-original':tight,'original.so':source}
known=json.loads((HERE/'inputs.json').read_text())
with tempfile.TemporaryDirectory(prefix='patchelf-native-publication-')as tmp:
 w=Path(tmp);(w/'inputs').mkdir();old=os.umask(0o002)
 try:
  for name,data in images.items():
   (w/'inputs'/name).write_bytes(data)
   if name in known:assert sha(w/'inputs'/name)==known[name]['sha']
 finally:os.umask(old)
 script=(HERE/'controls.py').read_text();needle="elf=Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7'";assert script.count(needle)==1
 (w/'controls.py').write_text(script.replace(needle,"elf=t/'inputs'/'original.so'"))
 shutil.copy2(HERE/'record-controls.py',w/'record-controls.py');(w/'selected').symlink_to(a.selected.resolve())
 sp.run([sys.executable,w/'record-controls.py',a.native.resolve(),HERE/'expected-3785.json'],check=True)
 result=json.loads((w/'native-controls-comparison.json').read_text())
 assert result['mismatches']==json.loads((HERE/'expected-mismatches.json').read_text()), result['mismatches']
 if a.report:a.report.write_text(json.dumps(result,indent=2)+'\n')
print('REPRODUCED diagnostic:26 actual commands; stock original differs from frozen facts;25 match. Not a parity pass.')
