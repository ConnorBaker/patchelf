from pathlib import Path
import sys,subprocess,json,gzip,hashlib
d=Path(sys.argv[1]);p=d/'pkg';libs=p/'libs';libs.mkdir(parents=True);q=d/'guest/usr/bin/qemu-mipsel-static';root=d/'guest/cross-mips/prefix/usr/mipsel-linux-gnu';obs={}
def run(cmd):return subprocess.run(list(map(str,cmd)),capture_output=True)
for lib in ['libfoo','libbar']:
 (libs/(lib+'.so')).write_bytes(gzip.decompress(subprocess.check_output(['git','show','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+lib+'.gz'])))
for source in ['free','occupied']:
 s=d/'cases'/source;s.chmod(0o755);obs[source]={}
 original=run([q,'-L',root,'-E','LD_LIBRARY_PATH='+str(libs),s]);assert original.returncode==46
 for editor in ['previous','candidate','reference']:
  dst=p/'executable';proc=run([d/editor,'--force-rpath','--set-rpath','/nonexistent:$ORIGIN/libs','--output',dst,s]);assert proc.returncode==0
  dst.chmod(0o755);a=run([q,'-L',root,dst]);m=d/'package-after-move';p.rename(m)
  try:
   b=run([q,'-L',root,m/'executable']);lib=m/'libs/libbar.so';off=lib.with_suffix('.held');lib.rename(off)
   try:c=run([q,'-L',root,m/'executable'])
   finally:off.rename(lib)
  finally:m.rename(p)
  row=[[v.returncode,v.stdout.decode(),v.stderr.decode()] for v in (a,b,c)];obs[source][editor]=row;assert [v[0] for v in row]==[46,46,127],row
out=dict(observations=obs,tools={str(x.relative_to(d)):hashlib.sha256(x.read_bytes()).hexdigest() for x in [q,root/'lib/ld.so.1',root/'lib/libc.so.6',libs/'libfoo.so',libs/'libbar.so']})
(d/'cases/guests.json').write_text(json.dumps(out,indent=2)+'\n')
