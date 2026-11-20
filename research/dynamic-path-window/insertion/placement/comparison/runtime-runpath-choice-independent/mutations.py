import struct,sys,json
from hashlib import sha256
from pathlib import Path
from elf_refs import decode, perturb
w=Path(sys.argv[1]);w.mkdir(exist_ok=True)
source=Path(sys.argv[2]).read_bytes();rows,old=decode(source)
out={}
def emit(name,b):
 refs=decode(b)[1]
 path=lambda r:r[0] in (15,29)
 groups=[[r for r in refs if path(r)],[r for r in refs if not path(r)]]
 oldgs=[[r for r in old if path(r)],[r for r in old if not path(r)]]
 (w/(name+'.elf')).write_bytes(b)
 out[name]=dict(source_sha256=sha256(b).hexdigest(),refs=refs,projected=groups,
                equal_full=refs==old,equal_projected=groups==oldgs)
emit('unchanged',source)
emit('mode',perturb(source,29,new_tag=15))
needed=[r for r in rows if r[1]==1]
emit('duplicate',perturb(source,1,new_value=needed[1][2]))
b=bytearray(source)
struct.pack_into('<Q',b,needed[0][0]+8,needed[1][2]);struct.pack_into('<Q',b,needed[1][0]+8,needed[0][2])
emit('order',bytes(b))
emit('numeric',perturb(source,21,new_value=1234))
last=next(r[0] for r in rows if r[1]==29);first=rows[0][0]
b=bytearray(source);b[first:last+16]=source[last:last+16]+source[first:last];emit('path-interleaving',bytes(b))
for t in (14,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff):
 emit(f'additional-{t}',perturb(source,21,new_tag=t,new_value=needed[0][2]))
assert out['numeric']['equal_projected'] and out['numeric']['equal_full']
assert out['path-interleaving']['equal_projected'] and not out['path-interleaving']['equal_full']
for k in ('duplicate','order','mode'):
 assert not out[k]['equal_projected']
(w/'independent.json').write_text(json.dumps(out,indent=2)+'\n')
