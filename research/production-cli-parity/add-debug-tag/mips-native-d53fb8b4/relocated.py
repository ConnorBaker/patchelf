from pathlib import Path
import sys,shutil,subprocess,json,hashlib,os
w=Path(sys.argv[1]);p=w/'install';q=w/'guest/usr/bin/qemu-mipsel-static';sysroot=w/'guest/cross-mips/prefix/usr/mipsel-linux-gnu';(p/'lib').mkdir(parents=True);rows={}
def guest(bin):
 z=subprocess.run([q,'-L',sysroot,bin],capture_output=True,env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','QEMU_SET_ENV')});return [z.returncode,z.stdout.decode(),z.stderr.decode()]
def install(src,name):
 dst=p/name;shutil.copyfile(w/src,dst);dst.chmod(0o755);return dst
for actor in ('lean','cpp'):
 for original in ('relative','source'):
  for order in ('df','fd'):
   for src,dst in [(actor+'-'+original+'-'+order,'program'),(actor+'-libfoo','lib/libfoo.so'),(actor+'-libbar','lib/libbar.so')]:install(src,dst)
   initial=guest(p/'program');m=w/'moved-install';p.rename(m)
   try:
    moved=guest(m/'program');prov=m/'lib/libbar.so';hidden=prov.with_name('held');prov.rename(hidden)
    try:missing=guest(m/'program')
    finally:hidden.rename(prov)
   finally:m.rename(p)
   rows[f'{actor}/{original}/{order}']=[initial,moved,missing]
   assert [z[0] for z in (initial,moved,missing)]==[46,46,127]
# Reopening the single-NULL refusal as a real provider checks whether its capacity limit concerns a usable input.
for foo in ('full','cpp-full'):
 for src,dst in [('lean-relative-fd','program'),(foo,'lib/libfoo.so'),('lean-libbar','lib/libbar.so')]:install(src,dst)
 rows['one-null/'+foo]=guest(p/'program')
(w/'relocated.json').write_text(json.dumps(rows,indent=2)+'\n')
