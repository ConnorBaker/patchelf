"""Test untouched absolute file-offset reads and unique marker membership on original and self-reading executables."""
from pathlib import Path
import sys,os,hashlib,subprocess,json
old,mid,d9,new,cpp,rootbase,rootstamped,out=map(lambda x:Path(x).resolve(),sys.argv[1:]);out.mkdir()
pos=16000; key=b'ELF-application-region'+bytes(range(17))+b'-end'
a,b=rootbase.read_bytes(),rootstamped.read_bytes();assert a[:pos]+key+a[pos+len(key):]==b and b.count(key)==1 and b.find(key)==pos
def stamp(path):
 b=path.read_bytes();assert b[pos:pos+len(key)]==bytes(len(key)) and key not in b
 path.write_bytes(b[:pos]+key+b[pos+len(key):])
digest=14695981039346656037
for c in key:digest=((digest^c)*1099511628211)&((1<<64)-1)
cfile=out/'observe.c'
cfile.write_text('''#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
int main(void) {
  int fd = open("/proc/self/exe", O_RDONLY);
  unsigned char data[%d];
  if (fd < 0 || pread(fd, data, sizeof data, %d) != sizeof data) return 3;
  uint64_t value = UINT64_C(14695981039346656037);
  for (unsigned i = 0; i < sizeof data; ++i) value = (value ^ data[i]) * UINT64_C(1099511628211);
  printf("%%016llx\\n", (unsigned long long)value);
  return value == UINT64_C(%d) ? 0 : 4;
}
'''%(len(key),pos,digest))
probe=out/'observe';subprocess.run(['cc',cfile,'-Wl,-rpath,/old','-o',probe],check=True)
def run(args):
 r=subprocess.run(args,capture_output=True);return [r.returncode,r.stdout.hex(),r.stderr.hex()]
negative=run([probe]);assert negative[0]==4;stamp(probe);assert run([probe])[0]==0
def rd(p):
 b=p.read_bytes();return {'sha':hashlib.sha256(b).hexdigest(),'size':len(b),'copies':b.count(key),'first':b.find(key),'observableAt16000':b[pos:pos+len(key)]==key,'guest':run([p]),'rpath':run([cpp,'--print-rpath',p])}
r={'expectedBytes':key.hex(),'expectedFNV64':hex(digest),'unstampedGuest':negative,'originals':{},'runs':{}}
for name,src in [('original',rootstamped),('self',probe)]:
 r['originals'][name]=rd(src)
 for nm,exe in [('fc6',old),('9459',mid),('d9',d9),('1b',new),('upstream',cpp)]:
  for mode,opts in [('plain',[]),('debug',['--debug']),('force',['--force-rpath']),('compound',['--print-rpath'])]:
   for typ,req in [('short','/n'),('long','/lib/'+'z'*200)]:
    k='-'.join((name,nm,mode,typ));f=out/k;rr=run([exe,*opts,'--set-rpath',req,'--output',f,src])
    r['runs'][k]={'status':rr,'out':rd(f) if rr[0]==0 else None}
 assert r['originals'][name]==rd(src)
(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
