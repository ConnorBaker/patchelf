from pathlib import Path
import gzip,hashlib,json,struct,subprocess as sp,sys
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None
work, repo, normal, selected=map(Path,sys.argv[1:])
srcs={'mold':'pht-origin/x86-mold.elf.gz','warn':'invalid-elf/needed-views/print-effects/unnamed-section.elf.gz'}
for n,p in srcs.items(): (work/n).write_bytes(gzip.decompress((repo/'research/production-cli-parity'/p).read_bytes()))
raw=(work/'mold').read_bytes()
for index in (12,15,20,29,33):
    b=bytearray(raw); shoff=struct.unpack_from('<Q',b,40)[0]; sz=struct.unpack_from('<H',b,58)[0]
    struct.pack_into('<I',b,shoff+sz*index,0); (work/f'mold-{index}').write_bytes(b)
b=bytearray(raw);struct.pack_into('<Q',b,struct.unpack_from('<Q',raw,40)[0]+10*64+32,0);(work/'rel-short').write_bytes(b)
b=bytearray((work/'mold-12').read_bytes()); struct.pack_into('<Q',b,struct.unpack_from('<Q',raw,40)[0]+10*64+32,0);(work/'both').write_bytes(b)
rows=[]
for n in ('mold','mold-12','mold-15','mold-20','mold-29','mold-33','rel-short','both','warn'):
 for label,exe in (('6873',normal),('selected',selected)):
  for sink in ('pipe','full') if n=='warn' else ('pipe',):
   src=work/n;dst=work/f'out-{label}-{n}-{sink}'
   name='/x' if n=='warn' else '/lib/'+'r'*200
   with open('/dev/full','wb') as full:
    p=sp.run([str(exe),'--output',str(dst),'--set-rpath',name,str(src)],capture_output=False,stdout=sp.PIPE,stderr=full if sink=='full' else sp.PIPE)
   rows.append(dict(source=n,sha=sha(src),exe=label,sink=sink,rc=p.returncode,stderr=p.stderr.decode() if p.stderr is not None else None,stdout=p.stdout.decode(),out=sha(dst)))
(work/'warnings.json').write_text(json.dumps(rows,indent=2)+'\n')
for r in rows: print(r['source'],r['exe'],r['sink'],r['rc'],r['stderr'],r['out'])
