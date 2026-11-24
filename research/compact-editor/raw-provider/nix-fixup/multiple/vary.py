from pathlib import Path
import os,subprocess as sp,shutil,sys,re,signal
d,tool=map(Path,sys.argv[1:]);fixture=d/'changing'; fixture.mkdir(exist_ok=True); a=fixture/'first'; b=fixture/'later'
a.mkdir(exist_ok=True);b.mkdir(exist_ok=True)
name='libbz2.so.1.0'; provider=Path('/usr/lib/aarch64-linux-gnu') / name
for loc in (a/name,b/name): loc.unlink(missing_ok=True)
(b/name).symlink_to(provider)
file=fixture/'bzip';shutil.copy('/usr/bin/bzip2',file)
def ok(*args): return sp.check_output([tool,*args,file])
ok('--add-needed',name)
assert ok('--print-needed').splitlines().count(name.encode())==2
path=os.fsencode(a)+b':'+os.fsencode(b)+b':'+os.fsencode(fixture/'dead')
ok('--set-rpath',path)
shutil.copyfile(file,fixture/"source")
os.mkfifo(a/name)
tr=fixture/'trace'
p=sp.Popen(['strace','-f','-qq','-s','4096','-e','trace=openat','-o',tr,tool,'--shrink-rpath',file])
signal.alarm(10)
fd=os.open(a/name,os.O_WRONLY)
(a/'replacement').symlink_to(provider);os.replace(a/'replacement',a/name)
header=bytearray(provider.read_bytes()[:52]);header[18:20]=b'\x03\x00'
assert os.write(fd,header)==52;os.close(fd)
rc=p.wait(10);signal.alarm(0)
assert rc==0
calls=[m[1] for ln in tr.read_text().splitlines() if (m:=re.search(r'openat\([^,]+, "([^"]+)"',ln)) and m[1].startswith(str(fixture)+'/') and Path(m[1]).name.startswith(('lib','ld-'))]
assert calls.count(str(a/name))==2 and calls.count(str(b/name))==1
actual=ok('--print-rpath').rstrip(b'\n')
assert actual==os.fsencode(a)+b':'+os.fsencode(b)
payload=b'changed names\n'*200
assert sp.check_output([file,'-dc'],input=sp.check_output([file,'-c'],input=payload))==payload
print(' | '.join(s.replace(str(fixture),'$P') for s in calls))
print(actual.replace(os.fsencode(fixture),b'$P').decode(),len(payload))
